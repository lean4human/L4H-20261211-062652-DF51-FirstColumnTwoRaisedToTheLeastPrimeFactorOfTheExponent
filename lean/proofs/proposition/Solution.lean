import Target

/-- The first-column formula from Ma and Zhang's version-2 manuscript. -/
theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  have hnPos : 0 < n := by omega
  have hprime : n.minFac.Prime := Nat.minFac_prime (by omega)
  obtain ⟨h, hnh⟩ := Nat.minFac_dvd n
  have hhPos : 0 < h := by
    by_contra! hzero
    have : h = 0 := by omega
    simp [this] at hnh
    omega
  have hWitness : 2 ^ n.minFac ∈ {m : ℕ | 1 < m ∧ kageyAdm n 1 m} := by
    refine ⟨?_, 1, h, 2, by norm_num, by omega, hhPos, ?_, by norm_num, ?_⟩
    · exact one_lt_pow₀ (by norm_num) hprime.ne_zero
    · have hmul := Nat.mul_le_mul_right h hprime.two_le
      omega
    · simp only [one_pow, one_mul, ← pow_mul, ← hnh]
  unfold kageyT
  refine le_antisymm (csInf_le' hWitness) (le_csInf ⟨_, hWitness⟩ ?_)
  intro m hm
  obtain ⟨hm, x, y, c, _, _, hyPos, hyLt, _, hEq⟩ := hm
  obtain ⟨d, e, hcop, hnd, hye⟩ := Nat.exists_coprime n y
  have hg : 0 < n.gcd y := Nat.gcd_pos_of_pos_left y hnPos
  have hd : 2 ≤ d := by
    by_contra! hdSmall
    have hdPos : d ≠ 0 := by
      intro hdZero
      simp [hdZero] at hnd
      omega
    have hdOne : d = 1 := by omega
    have hle := Nat.le_of_dvd hyPos (Nat.gcd_dvd_right n y)
    simp [hdOne] at hnd
    omega
  have hdDvd : d ∣ n := ⟨n.gcd y, hnd⟩
  have hMin : n.minFac ≤ d := (Nat.le_minFac'.mp (Or.inr le_rfl)) d hd hdDvd
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hf : 0 < m.factorization p :=
    hp.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd m)
  have hPow : m ^ y = c ^ n := by simpa only [one_pow, one_mul] using hEq
  have hFactors : y * m.factorization p = n * c.factorization p := by
    simpa [Nat.factorization_pow] using congrArg (fun z : ℕ => z.factorization p) hPow
  have hDiv : n ∣ y * m.factorization p := ⟨c.factorization p, hFactors⟩
  have hCancel : d ∣ e * m.factorization p := by
    apply Nat.dvd_of_mul_dvd_mul_right hg
    simpa only [← hnd, ← hye, mul_right_comm] using hDiv
  have hExp : d ≤ m.factorization p := Nat.le_of_dvd hf (hcop.dvd_of_dvd_mul_left hCancel)
  calc
    2 ^ n.minFac ≤ 2 ^ m.factorization p := Nat.pow_le_pow_right (by norm_num) (hMin.trans hExp)
    _ ≤ p ^ m.factorization p := Nat.pow_le_pow_left hp.two_le _
    _ ≤ m := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m p)
