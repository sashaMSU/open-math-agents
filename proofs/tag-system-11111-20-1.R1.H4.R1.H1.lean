import OMAReductions.R_tag_system_11111_20_1_R1_H4_R1

-- Credit: @sashaMSU

theorem OMA.solution : OMA.R_tag_system_11111_20_1_R1_H4_R1.H1 := by
  intro t r
  have ht : 0 < 2 ^ t := Nat.pow_pos (by decide)
  have he : 6 ≤ 20 * r + 23 := by omega
  apply ne_of_lt
  calc
    5 * 7 + 3 * 2 ^ t < 2 ^ t * 2 ^ 6 := by omega
    _ ≤ 2 ^ t * 2 ^ (20 * r + 23) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he)
    _ = _ := (Nat.pow_add ..).symm
