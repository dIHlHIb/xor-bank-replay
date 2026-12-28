// Combinational replay masks. The controller defers set bits to its second round.
// Word addresses, fixed stride 2^K, full vector width 2^M, N > M+K.
// Bank index is the XOR of successive M-bit address chunks (zero extended).
module displacement #(parameter N=15, M=5, K=0)
  (input [N-1:0] base, output [M-1:0] delta);
  localparam Q = N-M-K;
  wire [Q-1:0] q = base[N-1:M+K];
  wire [Q-1:0] toggled;
  assign toggled[0] = 1'b1;
  for (genvar i=1; i<Q; i=i+1) begin : carry
    assign toggled[i] = &q[i-1:0];
  end
  for (genvar j=0; j<M; j=j+1) begin : fold
    wire [Q-1:0] terms;
    for (genvar i=0; i<Q; i=i+1) begin : column
      assign terms[i] = (i % M == j) ? toggled[i] : 1'b0;
    end
    assign delta[j] = ^terms;
  end
endmodule

module end_replay #(parameter N=15, M=5, K=0)
  (input [N-1:0] base, output [(1<<M)-1:0] replay);
  localparam B = 1<<M;
  wire [M-1:0] r = base[K+:M];
  wire [M-1:0] delta, period_mask;
  displacement #(N,M,K) boundary(base, delta);
  for (genvar j=0; j<M; j=j+1) begin : mask_bits
    assign period_mask[j] = |delta[M-1:j];
  end
  wire [M-1:0] top = period_mask ^ (period_mask >> 1);
  wire head = |(r & top);
  wire [M-1:0] length = (head ? -r : r) & period_mask;
  for (genvar i=0; i<B; i=i+1) begin : lanes
    assign replay[i] = head ? (length > i) : (length > B-1-i);
  end
endmodule

// A stronger baseline: it uses the same displacement and defers exactly one
// request per duplicate, selecting the copy in the incoming aligned block.
module lane_replay #(parameter N=15, M=5, K=0)
  (input [N-1:0] base, output [(1<<M)-1:0] replay);
  localparam B = 1<<M;
  wire [M-1:0] r = base[K+:M];
  wire [M-1:0] delta;
  displacement #(N,M,K) boundary(base, delta);
  for (genvar i=0; i<B; i=i+1) begin : lanes
    wire [M:0] slot = {1'b0, r} + i;
    wire [M-1:0] partner = slot[M-1:0] ^ delta;
    assign replay[i] = slot[M] && (partner >= r);
  end
endmodule

// Simple legal baseline: serve the larger aligned portion first.
module split_replay #(parameter N=15, M=5, K=0)
  (input [N-1:0] base, output [(1<<M)-1:0] replay);
  localparam B = 1<<M;
  wire [M-1:0] r = base[K+:M];
  for (genvar i=0; i<B; i=i+1) begin : lanes
    wire incoming = (r > B-1-i);
    assign replay[i] = r[M-1] ? !incoming : incoming;
  end
endmodule
