import Target

private def cycleWord (i : ℕ) : Fin 3 :=
  ⟨i % 3, Nat.mod_lt _ (by decide)⟩

private theorem cycleWord_uniformlyRecurrent : akmpUniformlyRecurrent cycleWord := by
  intro i n
  refine ⟨n + 2, ?_⟩
  intro j
  let r := (i + 3 - j % 3) % 3
  refine ⟨j + r, by omega, ?_, ?_⟩
  · have hr : r < 3 := Nat.mod_lt _ (by decide)
    omega
  · unfold akmpFactor
    congr 1
    funext t
    apply Fin.ext
    change (j + r + t.val) % 3 = (i + t.val) % 3
    dsimp [r]
    omega

private theorem cycleWord_palindrome_length_le_one
    (i : ℕ) (p : List (Fin 3)) (hp : List.Palindrome p)
    (hfactor : p = akmpFactor cycleWord i p.length) : p.length ≤ 1 := by
  have residue_eq (j : ℕ) (hj : j < p.length) :
      (i + j) % 3 = (i + (p.length - 1 - j)) % 3 := by
    have hrev : j < p.reverse.length := by simpa using hj
    have hmirror : p[j] = p[p.length - 1 - j] := by
      calc
        p[j] = p.reverse[j] := by simp only [hp.reverse_eq]
        _ = p[p.length - 1 - j] := List.getElem_reverse hrev
    have hread (k : ℕ) (hk : k < p.length) :
        p[k].val = (i + k) % 3 := by
      rw [List.getElem_of_eq hfactor]
      simp [akmpFactor, cycleWord]
    simpa only [hread] using congrArg Fin.val hmirror
  by_contra h
  have hfirst := residue_eq 0 (by omega)
  have hsecond := residue_eq 1 (by omega)
  omega

private theorem cycleWord_factor_palLength (i n : ℕ) :
    akmpPalLength (akmpFactor cycleWord i n) = n := by
  let w := akmpFactor cycleWord i n
  have hw : w.length = n := by simp [w, akmpFactor]
  have hsingle : ∃ pieces : List (List (Fin 3)),
      pieces.length = n ∧ pieces.flatten = w ∧
      ∀ p ∈ pieces, p ≠ [] ∧ List.Palindrome p := by
    refine ⟨w.map (fun a => [a]), by simpa using hw,
      List.flatMap_singleton' w, ?_⟩
    simp [List.Palindrome.singleton]
  apply Nat.le_antisymm (Nat.sInf_le hsingle)
  apply le_csInf ⟨n, hsingle⟩
  rintro k ⟨pieces, hk, hflat, hpal⟩
  have hpiece (p : List (Fin 3)) (hp : p ∈ pieces) : p.length = 1 := by
    have hpos : 0 < p.length := List.length_pos_iff.mpr (hpal p hp).1
    obtain ⟨l, r, hinfix⟩ := List.infix_of_mem_flatten hp
    have hsplit : l ++ p ++ r = w := hinfix.trans hflat
    have hfactor : p = akmpFactor cycleWord (i + l.length) p.length := by
      apply List.ext_getElem (by simp [akmpFactor])
      intro j hj hj'
      have hindex : l.length + j < (l ++ p ++ r).length := by
        simp only [List.length_append]
        omega
      calc
        p[j] = (l ++ p ++ r)[l.length + j] := by
          rw [List.getElem_append_left (by simp only [List.length_append]; omega)]
          rw [List.getElem_append_right (by omega)]
          congr 1
          omega
        _ = (akmpFactor cycleWord (i + l.length) p.length)[j] := by
          rw [List.getElem_of_eq hsplit]
          simp [w, akmpFactor, Nat.add_assoc]
    have hle := cycleWord_palindrome_length_le_one _ p (hpal p hp).2 hfactor
    omega
  have hlength : pieces.flatten.length = pieces.length := by
    have hones : pieces.map List.length = List.replicate pieces.length 1 := by
      rw [List.map_eq_replicate_iff]
      exact hpiece
    simp [List.length_flatten, hones]
  rw [hflat, hw, hk] at hlength
  exact hlength.le

private theorem cycleWord_maxFactorPalLength (n : ℕ) :
    akmpMaxFactorPalLength cycleWord n = n := by
  unfold akmpMaxFactorPalLength
  have hrange : Set.range (fun i : ℕ => akmpPalLength (akmpFactor cycleWord i n)) =
      {n} := by
    ext k
    simp [cycleWord_factor_palLength, eq_comm]
  rw [hrange, csSup_singleton]

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨3, cycleWord, 1, cycleWord_uniformlyRecurrent, by norm_num, ?_⟩
  intro n
  rw [one_mul, cycleWord_maxFactorPalLength, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  exact_mod_cast (show n ≤ n ^ 2 by cases n <;> nlinarith)
