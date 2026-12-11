import OMAReductions.R_oeis_a064915_R1_H1_R1_H2_R1

namespace OMA.A064915To1800

private def candidates : List ℕ := [2, 3, 5, 7, 11, 13, 19, 23, 29, 31, 37, 41, 67, 73]

/-- Trial division through 42 suffices below (43^2). -/
private def primeFlag (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range 41).all fun i =>
    decide (p < (i + 2) * (i + 2) ∨ p % (i + 2) ≠ 0)

private lemma prime_of_flag {p : ℕ} (hp : p < 43 * 43) (h : primeFlag p = true) :
    p.Prime := by
  unfold primeFlag at h
  obtain ⟨hp₂, hdiv⟩ := Bool.and_eq_true_iff.mp h
  refine Nat.prime_def_le_sqrt.mpr ⟨of_decide_eq_true hp₂, ?_⟩
  intro d hd₀ hd₁ hdp
  have hdSq : d * d ≤ p := (Nat.mul_le_mul hd₁ hd₁).trans (Nat.sqrt_le p)
  have hd₄₃ : d < 43 := by
    by_contra! hb
    exact (not_le_of_gt hp) ((Nat.mul_le_mul hb hb).trans hdSq)
  have hi : d - 2 ∈ List.range 41 := List.mem_range.mpr (by omega)
  have ht := List.all_eq_true.mp hdiv (d - 2) hi
  rw [Nat.sub_add_cancel hd₀] at ht
  exact (of_decide_eq_true ht).elim (not_lt_of_ge hdSq)
    (fun hn => hn (Nat.mod_eq_zero_of_dvd hdp))

/-- The 120 odd integers in the interval have a prime partner in the short list. -/
private theorem checked :
    ((List.range 120).all fun i =>
      candidates.any fun q =>
        decide (4 * q ≤ 1561 + 2 * i) &&
          primeFlag q && primeFlag (1561 + 2 * i - 4 * q)) = true := by
  decide +kernel

private theorem witness {n : ℕ} (hlo : 1560 < n) (hhi : n ≤ 1800)
    (ho : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  let i := (n - 1561) / 2
  have hi : i < 120 := by dsimp [i]; omega
  have hn : n = 1561 + 2 * i := by dsimp [i]; omega
  have hc := List.all_eq_true.mp checked i (List.mem_range.mpr hi)
  obtain ⟨q, -, hq⟩ := List.any_eq_true.mp hc
  obtain ⟨hqb, hpFlag⟩ := Bool.and_eq_true_iff.mp hq
  obtain ⟨hqb, hqFlag⟩ := Bool.and_eq_true_iff.mp hqb
  have hqBound : 4 * q ≤ n := by rw [hn]; exact of_decide_eq_true hqb
  rw [← hn] at hpFlag
  refine ⟨n - 4 * q, q, prime_of_flag (by omega) hpFlag, prime_of_flag (by omega) hqFlag, ?_⟩
  norm_num
  omega

end OMA.A064915To1800

theorem OMA.solution : OMA.R_oeis_a064915_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi ho
  exact OMA.A064915To1800.witness hlo hhi ho
