import Mathlib

/-- The length-n factor of a one-sided infinite word beginning at position i. -/
def akmpFactor {A : Type} (u : ℕ → A) (i n : ℕ) : List A :=
  List.ofFn (fun j : Fin n => u (i + j.val))

/-- Each factor occurs inside every window of some length depending on the factor. -/
def akmpUniformlyRecurrent {A : Type} (u : ℕ → A) : Prop :=
  ∀ i n : ℕ, ∃ B : ℕ, ∀ j : ℕ, ∃ k : ℕ,
    j ≤ k ∧ k + n ≤ j + B ∧ akmpFactor u k n = akmpFactor u i n

/-- The minimum number of nonempty palindromes whose concatenation is w. -/
noncomputable def akmpPalLength {A : Type} (w : List A) : ℕ :=
  sInf {k : ℕ | ∃ pieces : List (List A),
    pieces.length = k ∧ pieces.flatten = w ∧
    ∀ p ∈ pieces, p ≠ [] ∧ List.Palindrome p}

/-- The maximum palindromic length among the length-n factors of u. -/
noncomputable def akmpMaxFactorPalLength {A : Type} (u : ℕ → A) (n : ℕ) : ℕ :=
  sSup (Set.range (fun i : ℕ => akmpPalLength (akmpFactor u i n)))

/-- Ambrož–Kadlec–Masáková–Pelantová, §7(iv), with a single c for all n. -/
def wishpool_target_prop : Prop :=
  ∃ (a : ℕ) (u : ℕ → Fin a) (c : ℝ),
    akmpUniformlyRecurrent u ∧ 0 < c ∧
      ∀ n : ℕ, c * Real.sqrt (n : ℝ) ≤ (akmpMaxFactorPalLength u n : ℝ)
