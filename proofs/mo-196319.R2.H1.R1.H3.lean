import OMAReductions.R_mo_196319_R2_H1_R1

-- Credit: @sashaMSU

open Finset

private def contracts {m : ℕ} (S : Finset (Fin m × Fin m)) :
    {c : Fin m → Fin 10 // ∀ e ∈ S, c e.1 = c e.2} ≃
      (Quot (fun i j => (i,j) ∈ S) → Fin 10) where
  toFun c := Quot.lift c.val (fun i j h => c.property (i,j) h)
  invFun f := ⟨fun i => f (Quot.mk _ i), fun e he => congrArg f (Quot.sound he)⟩
  left_inv _ := rfl
  right_inv f := by
    funext q
    exact Quot.inductionOn q (fun _ => rfl)

private theorem countBySum {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (Nat.card {x // p x} : ℤ) = ∑ x, if p x then 1 else 0 := by
  rw [sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem OMA.solution : OMA.R_mo_196319_R2_H1_R1.H3 := by
  classical
  intro m E
  let w (c : Fin m → Fin 10) (e : Fin m × Fin m) : ℤ :=
    if c e.1 = c e.2 then -1 else 0
  have expand (c : Fin m → Fin 10) :
      (if ∀ e ∈ E, c e.1 ≠ c e.2 then (1 : ℤ) else 0) =
        ∑ S ∈ E.powerset, ∏ e ∈ S, w c e := by
    rw [← prod_one_add]
    by_cases h : ∀ e ∈ E, c e.1 ≠ c e.2
    · rw [if_pos h]
      exact (prod_eq_one fun e he => by simp [w, h e he]).symm
    rw [if_neg h]
    push Not at h
    obtain ⟨e, he, heq⟩ := h
    exact (prod_eq_zero he (by simp [w, heq])).symm
  rw [countBySum]
  simp_rw [expand]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  have card : (Nat.card {c : Fin m → Fin 10 // ∀ e ∈ S, c e.1 = c e.2} : ℤ) =
      10 ^ Nat.card (Quot (fun i j => (i,j) ∈ S)) := by
    rw [Nat.card_congr (contracts S), Nat.card_fun, Nat.card_fin, Nat.cast_pow]
    rfl
  rw [← card, countBySum, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  simp only [w, prod_ite_zero, prod_const, mul_ite, mul_one, mul_zero]
