/-!
# Laver tables

`op N a b` is the entry a*b of the Laver table on {1, …, N}, for N a power of two.
The element N plays the role of 0, so "a*b is zero" means `op N a b = N`.

The table is fixed by two rules, read from the last row up:
  N*b = b,   a*1 = a+1,   a*(b+1) = (a*b)*(a+1)   for a < N.
Every entry a*b with a < N is larger than a, so row a only uses rows below it.
-/
namespace Laver

/-- Row `a` of the table of size `N`, computed with depth `k`. Depth `N - a` is enough. -/
def row (N : Nat) : Nat → Nat → Nat → Nat
  | 0,     _, b => b
  | k + 1, a, b => if N ≤ a then b else Nat.repeat (fun x => row N k x (a + 1)) (b - 1) (a + 1)

/-- The entry a*b of the Laver table of size `N` (meant for `N = 2^m` and `1 ≤ a, b ≤ N`). -/
def op (N a b : Nat) : Nat := row N (N - a) a b

/-- a*b is zero in the table A_m on 2^m elements. -/
def Zero (m a b : Nat) : Prop := op (2 ^ m) a b = 2 ^ m

/-- a*b is nonzero in some table that has a column b. -/
def Appears (a b : Nat) : Prop := ∃ m, b ≤ 2 ^ m ∧ ¬ Zero m a b

end Laver
