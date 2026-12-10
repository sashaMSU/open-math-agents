import OMAReductions.R_oeis_a030127_R2

-- Credit: @sashaMSU

namespace SomosDivisibleTwelve

open Finset

private abbrev F := ZMod 3

private def partialSum (f : ℕ → F) (n : ℕ) : F :=
  ∑ i ∈ range n, f i

private theorem prefix_succ (f : ℕ → F) (n : ℕ) :
    partialSum f (n + 1) = partialSum f n + f n := sum_range_succ f n

private theorem prefix_pairs (f : ℕ → F) (h : ℕ) :
    partialSum f (2 * h) = partialSum (fun i => f (2 * i) + f (2 * i + 1)) h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [show 2 * (h + 1) = 2 * h + 1 + 1 by omega, prefix_succ, prefix_succ,
      ih, prefix_succ, add_assoc]

private theorem prefix_shift (f : ℕ → F) (n : ℕ) :
    partialSum (fun i => f (i + 1)) n = partialSum f (n + 1) - f 0 := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih => rw [prefix_succ, ih, prefix_succ f (n + 1)]; ring

private theorem prefix_interval (f : ℕ → F) {a b : ℕ} (h : a ≤ b) :
    (∑ i ∈ Ico a b, f i) = partialSum f b - partialSum f a := sum_Ico_eq_sub f h

private theorem prefix_append (f : ℕ → F) (m n : ℕ) :
    partialSum f (m + n) = partialSum f m + partialSum (fun i => f (m + i)) n := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    rw [← Nat.add_assoc, prefix_succ, ih, prefix_succ, add_assoc]

private theorem sum_reverse (f : ℕ → F) {r t : ℕ} (h : r ≤ t) :
    (∑ j ∈ Icc 1 r, f (t - j)) = ∑ i ∈ Ico (t - r) t, f i := by
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_reflect f 1 (by omega : r + 1 ≤ t + 1)]
  simp

private def weighted (f : ℕ → F) (i : ℕ) : F :=
  if i % 2 = 0 then f i else -f i

private def parityTerm (i : ℕ) : F :=
  if i % 2 = 0 then 0 else 2

private def evenIndicator (i : ℕ) : F :=
  if i % 2 = 0 then 1 else 0

/-- In the first half the second factor in each product is still an initial one. -/
private theorem early_eq (a : ℕ → F) {r t : ℕ} (ht : t < r)
    (init : ∀ i < 2 * r, a i = 1)
    (rec : ∀ u < 2 * r,
      a (2 * r + u) = ∑ j ∈ Icc 1 r, a (2 * r + u - j) * a (u + j)) :
    a (2 * r + t) = partialSum (fun i => a (2 * r + i)) t + (r - t : ℕ) := by
  calc
    a (2 * r + t) = ∑ j ∈ Icc 1 r, a (2 * r + t - j) * a (t + j) :=
      rec t (by omega)
    _ = ∑ j ∈ Icc 1 r, a (2 * r + t - j) := by
      apply sum_congr rfl
      intro j hj
      have hj' := mem_Icc.mp hj
      rw [init (t + j) (by omega), mul_one]
    _ = ∑ i ∈ Ico (r + t) (2 * r + t), a i := by
      rw [sum_reverse a (by omega : r ≤ 2 * r + t), show 2 * r + t - r = r + t by omega]
    _ = (∑ i ∈ Ico (r + t) (2 * r), a i) + ∑ i ∈ Ico (2 * r) (2 * r + t), a i := by
      exact (sum_Ico_consecutive a (by omega) (by omega)).symm
    _ = (r - t : ℕ) + partialSum (fun i => a (2 * r + i)) t := by
      congr 1
      · calc
          (∑ i ∈ Ico (r + t) (2 * r), a i) = ∑ _i ∈ Ico (r + t) (2 * r), (1 : F) := by
            apply sum_congr rfl
            intro i hi
            exact init i (mem_Ico.mp hi).2
          _ = _ := by
            rw [sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico, show 2 * r - (r + t) = r - t by omega]
      · unfold partialSum
        rw [range_eq_Ico, add_comm (2 * r) t]
        simpa [add_comm] using (sum_Ico_add a 0 t (2 * r)).symm
    _ = _ := add_comm _ _

private theorem early_parity (A : ℕ → F) {r : ℕ} (r_zero : (r : F) = 0)
    (early : ∀ t < r, A t = partialSum A t + ((r - t : ℕ) : F)) :
    ∀ t < r, A t = parityTerm t := by
  intro t
  induction t with
  | zero =>
    intro ht
    simpa [partialSum, parityTerm, r_zero] using early 0 ht
  | succ t ih =>
    intro ht
    have ht' : t < r := by omega
    have e := early (t + 1) ht
    have e' := early t ht'
    rw [prefix_succ, Nat.cast_sub (by omega : t + 1 ≤ r), Nat.cast_add, Nat.cast_one] at e
    rw [Nat.cast_sub (by omega : t ≤ r)] at e'
    have step : A (t + 1) = 2 * A t - 1 := by linear_combination e - e'
    have hp := ih ht'
    by_cases h : t % 2 = 0
    · have h' : (t + 1) % 2 ≠ 0 := by omega
      simp only [parityTerm, h, h', if_true, if_false] at hp ⊢
      rw [step, hp]
      decide
    · have h' : (t + 1) % 2 = 0 := by omega
      simp only [parityTerm, h, h', if_true, if_false] at hp ⊢
      rw [step, hp]
      decide

/-- In the second half, the early parity pattern gives a signed interval correction. -/
private theorem late_eq (a A : ℕ → F) {r s : ℕ} (hs : s < r)
    (shift : ∀ i, a (2 * r + i) = A i) (init : ∀ i < 2 * r, a i = 1)
    (rec : ∀ u < 2 * r,
      a (2 * r + u) = ∑ j ∈ Icc 1 r, a (2 * r + u - j) * a (u + j))
    (early : ∀ i < r, A i = parityTerm i) :
    A (r + s) = partialSum A (r + s) - partialSum A s -
      (partialSum (weighted A) (2 * s + 1) - partialSum (weighted A) s) := by
  have first :
      (∑ j ∈ Icc 1 r, a (2 * r + (r + s) - j) * a (r + s + j)) =
      ∑ i ∈ Ico s (r + s), A i * a (2 * (r + s) - i) := by
    calc
      _ = ∑ j ∈ Icc 1 r, A (r + s - j) * a (2 * (r + s) - (r + s - j)) := by
        apply sum_congr rfl
        intro j hj
        have hj' := mem_Icc.mp hj
        rw [show 2 * r + (r + s) - j = 2 * r + (r + s - j) by omega, shift,
          show 2 * (r + s) - (r + s - j) = r + s + j by omega]
      _ = _ := by
        rw [sum_reverse (fun i => A i * a (2 * (r + s) - i)) (by omega : r ≤ r + s),
          show r + s - r = s by omega]
  rw [← shift, rec (r + s) (by omega), first]
  have split := sum_Ico_consecutive (fun i => A i * a (2 * (r + s) - i))
    (by omega : s ≤ 2 * s + 1) (by omega : 2 * s + 1 ≤ r + s)
  rw [← split]
  have lower :
      (∑ i ∈ Ico s (2 * s + 1), A i * a (2 * (r + s) - i)) =
      ∑ i ∈ Ico s (2 * s + 1), (A i - weighted A i) := by
    apply sum_congr rfl
    intro i hi
    obtain ⟨his, hit⟩ := mem_Ico.mp hi
    rw [show 2 * (r + s) - i = 2 * r + (2 * s - i) by omega, shift, early (2 * s - i) (by omega)]
    have parity : (2 * s - i) % 2 = i % 2 := by omega
    by_cases h : i % 2 = 0 <;> simp [parityTerm, weighted, parity, h, mul_two, sub_neg_eq_add]
  have upper :
      (∑ i ∈ Ico (2 * s + 1) (r + s), A i * a (2 * (r + s) - i)) =
      ∑ i ∈ Ico (2 * s + 1) (r + s), A i := by
    apply sum_congr rfl
    intro i hi
    have hi' := mem_Ico.mp hi
    rw [init (2 * (r + s) - i) (by omega), mul_one]
  rw [lower, upper, sum_sub_distrib, prefix_interval A (by omega),
    prefix_interval (weighted A) (by omega), prefix_interval A (by omega)]
  ring


private theorem prefix_add_fn (f g : ℕ → F) (m : ℕ) :
    partialSum (fun i => f i + g i) m = partialSum f m + partialSum g m :=
  sum_add_distrib

private theorem prefix_sub_fn (f g : ℕ → F) (m : ℕ) :
    partialSum (fun i => f i - g i) m = partialSum f m - partialSum g m :=
  sum_sub_distrib f g

private theorem prefix_const (c : F) (h : ℕ) :
    partialSum (fun _ => c) h = (h : F) * c := by
  simp [partialSum, nsmul_eq_mul]

/-- Subtract the two interval-sum expressions for successive late terms. -/
private theorem late_step (A : ℕ → F) {r s : ℕ} (hs : s + 1 < r)
    (early : ∀ t < r, A t = parityTerm t)
    (late : ∀ t < r, A (r + t) = partialSum A (r + t) - partialSum A t -
      (partialSum (weighted A) (2 * t + 1) - partialSum (weighted A) t)) :
    A (r + (s + 1)) + A (r + s) = A (2 * s + 1) - A (2 * s + 2) - evenIndicator (s + 1) := by
  have adjust : weighted A s - A s = -evenIndicator (s + 1) := by
    by_cases h : s % 2 = 0
    · have h' : (s + 1) % 2 ≠ 0 := by omega
      simp [weighted, evenIndicator, h, h']
    · have h' : (s + 1) % 2 = 0 := by omega
      simp only [weighted, evenIndicator, early s (by omega : s < r), h, h', parityTerm,
        if_true, if_false]
      decide
  have oddW : weighted A (2 * s + 1) = -A (2 * s + 1) := by
    simp [weighted]
  have evenW : weighted A (2 * s + 2) = A (2 * s + 2) := by
    simp [weighted, show (2 * s + 2) % 2 = 0 by omega]
  have next := late (s + 1) hs
  rw [show r + (s + 1) = r + s + 1 by omega, prefix_succ A (r + s), prefix_succ A s,
    show 2 * (s + 1) + 1 = (2 * s + 1) + 1 + 1 by omega,
    prefix_succ (weighted A) ((2 * s + 1) + 1), prefix_succ (weighted A) (2 * s + 1),
    prefix_succ (weighted A) s, oddW, evenW] at next
  have prev := late s (by omega)
  have three : (3 : F) = 0 := by decide
  rw [show r + (s + 1) = r + s + 1 by omega]
  linear_combination next - prev + adjust + A (r + s) * three

private theorem late_odd_sum (A : ℕ → F) {r h : ℕ} (hr : r = 2 * h) (hr_pos : 0 < r)
    (hh : (h : F) = 0) (early : ∀ t < r, A t = parityTerm t)
    (late : ∀ t < r, A (r + t) = partialSum A (r + t) - partialSum A t -
      (partialSum (weighted A) (2 * t + 1) - partialSum (weighted A) t)) :
    A r = 0 ∧ partialSum (fun s => if s % 2 = 0 then 0 else A (r + s)) r = 1 := by
  let B := fun s => A (r + s)
  let E := fun i => A (2 * i)
  let O := fun i => A (2 * i + 1)
  have a0 : A 0 = 0 := by simpa [parityTerm] using early 0 hr_pos
  have esum : partialSum A r = 0 := by
    calc
      _ = partialSum (fun i => A (2 * i) + A (2 * i + 1)) h :=
        by rw [hr, prefix_pairs]
      _ = partialSum (fun _ => 2) h := by
        apply sum_congr rfl
        intro i hi
        have hi' := mem_range.mp hi
        change A (2 * i) + A (2 * i + 1) = 2
        rw [early (2 * i) (by omega), early (2 * i + 1) (by omega)]
        simp [parityTerm, show (2 * i) % 2 = 0 by omega]
      _ = 0 := by rw [prefix_const, hh, zero_mul]
  have wsum : partialSum (weighted A) r = 0 := by
    calc
      _ = partialSum (fun i => weighted A (2 * i) + weighted A (2 * i + 1)) h :=
        by rw [hr, prefix_pairs]
      _ = partialSum (fun _ => -2) h := by
        apply sum_congr rfl
        intro i hi
        have hi' := mem_range.mp hi
        simp [weighted, early _ (by omega : 2 * i < r), early _ (by omega : 2 * i + 1 < r),
          parityTerm, show (2 * i) % 2 = 0 by omega]
      _ = 0 := by rw [prefix_const, hh, zero_mul]
  have wone : partialSum (weighted A) 1 = 0 := by simp [partialSum, weighted, a0]
  have ar : A r = 0 := by
    simpa only [Nat.add_zero, Nat.mul_zero, Nat.zero_add, esum,
      show partialSum A 0 = 0 from rfl, show partialSum (weighted A) 0 = 0 from rfl,
      wone, sub_zero] using late 0 hr_pos
  refine ⟨ar, ?_⟩
  have pair_weight : partialSum (weighted A) (2 * r) = partialSum E r - partialSum O r := by
    rw [prefix_pairs, ← prefix_sub_fn]
    apply sum_congr rfl
    intro i _
    simp [E, O, weighted, sub_eq_add_neg, show (2 * i) % 2 = 0 by omega]
  have split_weight : partialSum (weighted A) (2 * r) = partialSum (weighted B) r := by
    rw [show 2 * r = r + r by omega, prefix_append, wsum, zero_add]
    apply sum_congr rfl
    intro i _
    simp [B, weighted, show (r + i) % 2 = i % 2 by omega]
  rw [split_weight] at pair_weight
  have even_sum : partialSum evenIndicator r = 0 := by
    calc
      _ = partialSum (fun i => evenIndicator (2 * i) + evenIndicator (2 * i + 1)) h :=
        by rw [hr, prefix_pairs]
      _ = partialSum (fun _ => 1) h := by
        apply sum_congr rfl
        intro i _
        simp [evenIndicator, show (2 * i) % 2 = 0 by omega]
      _ = 0 := by rw [prefix_const, hh, zero_mul]
  have sum_step :
      partialSum (fun s => B (s + 1) + B s) (r - 1) =
        partialSum (fun s => O s - E (s + 1) - evenIndicator (s + 1)) (r - 1) := by
    apply sum_congr rfl
    intro s hs
    have hs' := mem_range.mp hs
    simpa only [B, O, E, show 2 * (s + 1) = 2 * s + 2 by omega] using
      late_step A (by omega : s + 1 < r) early late
  have succ_pred : r - 1 + 1 = r := by omega
  have b0 : B 0 = 0 := by simpa [B] using ar
  have e0 : E 0 = 0 := by simpa [E] using a0
  rw [prefix_add_fn, prefix_sub_fn, prefix_sub_fn, prefix_shift B, prefix_shift E,
    prefix_shift evenIndicator, succ_pred, b0, e0, even_sum, sub_zero, sub_zero] at sum_step
  have b_last := prefix_succ B (r - 1)
  have o_last := prefix_succ O (r - 1)
  rw [succ_pred] at b_last o_last
  have last_eq : O (r - 1) = B (r - 1) := by
    simp only [O, B, show 2 * (r - 1) + 1 = r + (r - 1) by omega]
  rw [last_eq] at o_last
  have total : partialSum B r + partialSum B r + partialSum (weighted B) r = 1 := by
    have e0' : evenIndicator 0 = 1 := rfl
    rw [e0'] at sum_step
    linear_combination sum_step + pair_weight + b_last - o_last
  change partialSum (fun s => if s % 2 = 0 then 0 else B s) r = 1
  calc
    _ = partialSum (fun s => B s + B s + weighted B s) r := by
      apply sum_congr rfl
      intro i _
      by_cases hi : i % 2 = 0
      · have three : (3 : F) = 0 := by decide
        simp only [weighted, hi, if_true]
        linear_combination -B i * three
      · simp [weighted, hi]
    _ = _ := by rw [prefix_add_fn, prefix_add_fn, total]

/-- The numerator at index twice the order has residue two modulo three. -/
private theorem numerator_mod_three (a : ℕ → F) {r : ℕ} (hr : 0 < r) (hr6 : 6 ∣ r)
    (init : ∀ i < 2 * r, a i = 1)
    (rec : ∀ u < 2 * r,
      a (2 * r + u) = ∑ j ∈ Icc 1 r, a (2 * r + u - j) * a (u + j)) :
    (∑ j ∈ Icc 1 r, a (2 * r + 2 * r - j) * a (2 * r + j)) = 2 := by
  obtain ⟨k, hk⟩ := hr6
  let h := 3 * k
  have rh : r = 2 * h := by omega
  have h_mod : (h : F) = 0 := by
    have char : (3 : F) = 0 := by decide
    simp [h, Nat.cast_mul, char]
  have r_mod : (r : F) = 0 := by rw [rh, Nat.cast_mul, h_mod, mul_zero]
  let A := fun i => a (2 * r + i)
  have early : ∀ i < r, A i = parityTerm i := early_parity A r_mod (fun i hi =>
    early_eq a hi init rec)
  obtain ⟨ar, odd_sum⟩ := late_odd_sum A rh hr h_mod early
    (fun s hs => late_eq a A hs (fun _ => rfl) init rec early)
  have early_le : ∀ i ≤ r, A i = parityTerm i := by
    intro i hi
    rcases lt_or_eq_of_le hi with hlt | heq
    · exact early i hlt
    · subst i
      simpa [parityTerm, show r % 2 = 0 by omega] using ar
  calc
    _ = ∑ j ∈ Icc 1 r, A (r + (r - j)) * A (r - (r - j)) := by
      apply sum_congr rfl
      intro j hj
      have hj' := mem_Icc.mp hj
      simp only [A, show r + (r - j) = r + r - j by omega,
        show r - (r - j) = j by omega, show 2 * r + (r + r - j) = 2 * r + 2 * r - j by omega]
    _ = ∑ s ∈ range r, A (r + s) * A (r - s) := by
      rw [sum_reverse (fun s => A (r + s) * A (r - s)) le_rfl, Nat.sub_self, Nat.Ico_zero_eq_range]
    _ = ∑ s ∈ range r, 2 * (if s % 2 = 0 then 0 else A (r + s)) := by
      apply sum_congr rfl
      intro s hs
      have hs' := mem_range.mp hs
      rw [early_le (r - s) (by omega)]
      have parity : (r - s) % 2 = s % 2 := by omega
      by_cases h : s % 2 = 0 <;> simp [parityTerm, parity, h, mul_comm]
    _ = 2 := by
      rw [← mul_sum]
      change 2 * partialSum (fun s => if s % 2 = 0 then 0 else A (r + s)) r = 2
      rw [odd_sum, mul_one]

end SomosDivisibleTwelve

open SomosDivisibleTwelve Finset in

/-- Nonintegrality at the index twice the order when the order is a multiple of twelve. -/
theorem OMA.solution : OMA.R_oeis_a030127_R2.H1 := by
  classical
  intro n hn h12 S init rec
  obtain ⟨k, hk⟩ := h12
  let r := n / 2
  have nr : n = 2 * r := by dsimp [r]; omega
  have hr : 0 < r := by omega
  have hr6 : 6 ∣ r := ⟨k, by omega⟩
  have Rzero : (r : F) = 0 := by
    have hr_eq : r = 6 * k := by omega
    rw [hr_eq, Nat.cast_mul]
    have : (6 : F) = 0 := by decide
    rw [Nat.cast_ofNat, this, zero_mul]
  let z (m : ℕ) : ℤ :=
    if hm : m < 2 * n then Classical.choose (HannaSomos.Common.integral_before hn init rec m hm)
    else 0
  have hz (m : ℕ) (hm : m < 2 * n) : S m = (z m : ℚ) := by
    simp only [z, dif_pos hm]
    exact Classical.choose_spec (HannaSomos.Common.integral_before hn init rec m hm)
  let a (m : ℕ) : F := (z m : F)
  have ainit (m : ℕ) (hm : m < 2 * r) : a m = 1 := by
    have hq : (z m : ℚ) = 1 := (hz m (by omega)).symm.trans (init m (by omega))
    have hi : z m = 1 := by exact_mod_cast hq
    simp [a, hi]
  have lift_sum (m : ℕ) (hm : n ≤ m) (hm' : m ≤ 2 * n) :
      (∑ j ∈ Icc 1 r, S (m - j) * S (m - n + j)) =
      ((∑ j ∈ Icc 1 r, z (m - j) * z (m - n + j) : ℤ) : ℚ) := by
    push_cast
    apply sum_congr rfl
    intro j hj
    have hj' := mem_Icc.mp hj
    rw [hz (m - j) (by omega), hz (m - n + j) (by omega)]
  have arec (u : ℕ) (hu : u < 2 * r) :
      a (2 * r + u) = ∑ j ∈ Icc 1 r, a (2 * r + u - j) * a (u + j) := by
    have hs := rec (n + u) (by omega)
    change S (n + u) = (∑ j ∈ Icc 1 r, S (n + u - j) * S ((n + u) - n + j)) /
      S ((n + u) - n) at hs
    rw [init ((n + u) - n) (by omega), div_one, lift_sum (n + u) (by omega) (by omega),
      hz (n + u) (by omega)] at hs
    have hi : z (n + u) = ∑ j ∈ Icc 1 r, z (n + u - j) * z ((n + u) - n + j) := by
      exact_mod_cast hs
    have ha := congrArg (fun x : ℤ => (x : F)) hi
    push_cast at ha
    simpa only [a, Nat.add_sub_cancel_left, nr] using ha
  have sn : S n = (r : ℚ) := by
    calc
      S n = ∑ j ∈ Icc 1 r, S (n - j) * S j := by
        simpa only [r, Nat.sub_self, zero_add, init 0 (by omega), div_one] using rec n le_rfl
      _ = ∑ _j ∈ Icc 1 r, (1 : ℚ) := by
        apply sum_congr rfl
        intro j hj
        have hj' := mem_Icc.mp hj
        rw [init (n - j) (by omega), init j (by omega), mul_one]
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]; congr 1
  intro ⟨w, hw⟩
  have hq := rec (2 * n) (by omega)
  change S (2 * n) = (∑ j ∈ Icc 1 r, S (2 * n - j) * S (2 * n - n + j)) / S (2 * n - n)
    at hq
  rw [hw, lift_sum _ (by omega) le_rfl, show 2 * n - n = n by omega, sn] at hq
  have rnz : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne'
  have hi : w * (r : ℤ) = ∑ j ∈ Icc 1 r, z (2 * n - j) * z (n + j) := by
    exact_mod_cast (eq_div_iff rnz).mp hq
  have ha := congrArg (fun x : ℤ => (x : F)) hi
  push_cast at ha
  have hzero : (0 : F) = ∑ j ∈ Icc 1 r, a (2 * r + 2 * r - j) * a (2 * r + j) := by
    have hnn : 2 * n = 2 * r + 2 * r := by omega
    rw [hnn, nr] at ha
    simpa only [Rzero, mul_zero, a] using ha
  rw [numerator_mod_three a hr hr6 ainit arec] at hzero
  exact (by decide : (0 : F) ≠ 2) hzero
