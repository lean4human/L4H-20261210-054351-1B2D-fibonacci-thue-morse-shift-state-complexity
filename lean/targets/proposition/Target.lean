import Mathlib

/-- Legal binary Fibonacci inputs, including the empty word and leading zeros. -/
def FibonacciShift.legal (word : List (Fin 2)) : Prop :=
  word.IsChain (fun a b => a = 0 ∨ b = 0)

/-- The value of an MSD-first word with rightmost weight F₂. -/
def FibonacciShift.value : List (Fin 2) → ℕ
  | [] => 0
  | a :: word => a.val * Nat.fib (word.length + 2) + FibonacciShift.value word

/-- The parity of the occupied canonical Fibonacci indices. -/
def FibonacciShift.parity (n : ℕ) : Bool :=
  decide ((Nat.zeckendorf n).length % 2 = 1)

noncomputable def FibonacciShift.expected (c : ℕ) (word : List (Fin 2)) : Option Bool := by
  classical
  exact if FibonacciShift.legal word then
    some (FibonacciShift.parity (FibonacciShift.value word + c))
  else none

def FibonacciShift.runFrom {k : ℕ} (step : Fin k → Fin 2 → Option (Fin k)) :
    Fin k → List (Fin 2) → Option (Fin k)
  | state, [] => some state
  | state, a :: word =>
      (step state a).bind fun next => FibonacciShift.runFrom step next word

/-- An admissible size counts the start and every reachable state. -/
def FibonacciShift.admissible (c k : ℕ) : Prop :=
  ∃ (start : Fin k) (step : Fin k → Fin 2 → Option (Fin k)) (output : Fin k → Bool),
    step start 0 = some start ∧
    (∀ word, (FibonacciShift.runFrom step start word).map output =
      FibonacciShift.expected c word) ∧
    (∀ state, ∃ word, FibonacciShift.runFrom step start word = some state)

noncomputable def FibonacciShift.minimumStates (c : ℕ) : ℕ :=
  sInf {k | FibonacciShift.admissible c k}

/-- Moradi–Rampersad–Shallit, arXiv:2603.21645v1, Problem 1 on p. 13. -/
def wishpool_target_prop : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    a * (c : ℝ) ≤ (FibonacciShift.minimumStates c : ℝ) ∧
    (FibonacciShift.minimumStates c : ℝ) ≤ b * (c : ℝ)
