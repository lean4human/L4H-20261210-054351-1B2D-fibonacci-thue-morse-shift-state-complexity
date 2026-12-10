-- trureturing-ref: 60e05b8f00446405fcf3d4251896a4c004852ef7
import Target
import D5.S1.Digit.ZeckendorfProblem1Refutation

open D5.S0.Automata
open D5.S0.Automata.TypedPartialDFAO
open D5.S1.Digit

private theorem upstreamValue_eq (word : List (Fin 2)) :
    ZeckendorfRawWindow.value word = FibonacciShift.value word := by
  induction word with
  | nil => rfl
  | cons a word ih =>
      change a.val * Nat.fib (word.length + 2) + ZeckendorfRawWindow.value word =
        a.val * Nat.fib (word.length + 2) + FibonacciShift.value word
      rw [ih]

private theorem upstreamExpected_eq (c : ℕ) (word : List (Fin 2)) :
    ZeckendorfRawWindow.residual c [] word = FibonacciShift.expected c word := by
  by_cases h : FibonacciShift.legal word
  · have hu : BinaryZeckendorfLanguage.NoAdjacentOnes word := h
    simp only [ZeckendorfRawWindow.residual, List.nil_append, FibonacciShift.expected,
      if_pos hu, if_pos h, ZeckendorfRawWindow.parity, D5.S0.Conventions.wdigits,
      FibonacciShift.parity, upstreamValue_eq]
  · have hu : ¬ BinaryZeckendorfLanguage.NoAdjacentOnes word := h
    simp only [ZeckendorfRawWindow.residual, List.nil_append, FibonacciShift.expected,
      if_neg hu, if_neg h]

private theorem upstreamRunFrom_eq {k : ℕ} (machine : BaseAutomaton (Fin 2) (Fin k))
    (state : Fin k) (word : List (Fin 2)) :
    machine.runFrom state word = FibonacciShift.runFrom machine.step state word := by
  induction word generalizing state with
  | nil => rfl
  | cons a word ih =>
      simp only [BaseAutomaton.runFrom, FibonacciShift.runFrom, ih]

private theorem upstreamAdmissible_iff (c k : ℕ) :
    ZeckendorfResidualMachine.Admissible c k ↔ FibonacciShift.admissible c k := by
  constructor
  · rintro ⟨machine, output, hzero, houtput, hreach⟩
    refine ⟨machine.start, machine.step, output, hzero, ?_, ?_⟩
    · intro word
      simpa only [BaseAutomaton.run, upstreamRunFrom_eq, upstreamExpected_eq] using houtput word
    · intro state
      obtain ⟨word, hw⟩ := hreach state
      exact ⟨word, by simpa only [BaseAutomaton.run, upstreamRunFrom_eq] using hw⟩
  · rintro ⟨start, step, output, hzero, houtput, hreach⟩
    let machine : BaseAutomaton (Fin 2) (Fin k) := ⟨start, step⟩
    refine ⟨machine, output, hzero, ?_, ?_⟩
    · intro word
      simpa only [BaseAutomaton.run, upstreamRunFrom_eq, upstreamExpected_eq, machine]
        using houtput word
    · intro state
      obtain ⟨word, hw⟩ := hreach state
      exact ⟨word, by simpa only [BaseAutomaton.run, upstreamRunFrom_eq, machine] using hw⟩

private theorem upstreamMinimum_eq (c : ℕ) :
    ZeckendorfResidualMachine.minimumStates c = FibonacciShift.minimumStates c := by
  have counts :
      {k : ℕ | ZeckendorfResidualMachine.Admissible c k} =
        {k : ℕ | FibonacciShift.admissible c k} :=
    Set.ext (upstreamAdmissible_iff c)
  exact congrArg (fun sizes : Set ℕ => sInf sizes) counts

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply ZeckendorfProblem1Refutation.problem1_refuted
  simpa only [ZeckendorfProblem1Refutation.Problem1, upstreamMinimum_eq, wishpool_target_prop]
    using h
