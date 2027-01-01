import OMAReductions.R_oeis_a111489_R1

-- Credit: @sashaMSU
-- Credit: @thatoneguy006 for the threshold reduction.

theorem OMA.solution : OMA.R_oeis_a111489_R1.H2 := by
  intro p q hc hp
  have h := hc.1
  unfold Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_succ_eq_count hp, Nat.count_succ_eq_count hc.2,
    show q - (p + 1) + 1 = q - p by omega]
