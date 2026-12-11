import OMAReductions.R_oeis_a387759_R1

/-!
# The values of A387759 are positive nonprimes

Alternating powers of two and three give one infinite sequence satisfying
the rules. It follows inductively that every greedy prefix has an infinite
extension. In any such extension, a prime term makes the rule impossible
within the next two steps.
-/

open OMA.S_oeis_a387759

private def base (n : ℕ) : ℕ := if n % 2 = 0 then 2 else 3

private def exampleSeq (n : ℕ) : ℕ :=
  if n ≤ 1 then 1 else base n ^ (2 ^ max 1 (n-2))

private theorem base_bounds (n : ℕ) : 2 ≤ base n ∧ base n ≤ 3 := by
  unfold base
  split <;> decide

private theorem base_coprime (n : ℕ) : Nat.Coprime (base n) (base (n+1)) := by
  unfold base
  by_cases h : n%2 = 0
  · rw [if_pos h, if_neg (by omega)]
    decide
  · rw [if_neg h, if_pos (by omega)]
    decide

private theorem exampleSeq_pos (n : ℕ) : 0 < exampleSeq n := by
  unfold exampleSeq
  split
  · decide
  · exact pow_pos (by have := (base_bounds n).1; omega) _

private theorem exampleSeq_inc (n : ℕ) (hn : 1 ≤ n) :
    exampleSeq n < exampleSeq (n+1) := by
  by_cases h : n ≤ 2
  · interval_cases n <;> decide
  · have hn' : 3 ≤ n := by omega
    have he : 2 ^ max 1 (n+1-2) = 2 * 2 ^ max 1 (n-2) := by
      rw [max_eq_right (by omega : 1 ≤ n+1-2), max_eq_right (by omega : 1 ≤ n-2)]
      rw [show n+1-2 = (n-2)+1 by omega, pow_succ, mul_comm]
    have hb : base n < base (n+1) ^ 2 := by
      have hlow := (base_bounds (n+1)).1
      have hhigh := (base_bounds n).2
      nlinarith
    rw [exampleSeq, exampleSeq, if_neg (by omega : ¬ n ≤ 1),
      if_neg (by omega : ¬ n+1 ≤ 1), he, pow_mul]
    exact pow_lt_pow_left₀ hb (by positivity) (by positivity)

private theorem exampleSeq_good : Good exampleSeq := by
  refine ⟨by decide, by decide, by decide, fun n _ => exampleSeq_pos n, ?_, ?_⟩
  · have hmono : StrictMono (fun n => exampleSeq (n+1)) :=
      strictMono_nat_of_lt_succ (fun n => exampleSeq_inc (n+1) (by omega))
    intro n hn m hm he
    have hn' : 1 ≤ n := hn
    have hm' : 1 ≤ m := hm
    have h := hmono.injective (show exampleSeq ((n-1)+1) = exampleSeq ((m-1)+1) by
      simpa [Nat.sub_add_cancel hn', Nat.sub_add_cancel hm'] using he)
    omega
  · intro n hn
    have horder : exampleSeq (n-2) < exampleSeq (n-1) := by
      simpa only [show n-2+1=n-1 by omega] using exampleSeq_inc (n-2) (by omega)
    refine ⟨fun h => (not_lt_of_gt horder h).elim, fun _ => ⟨?_, ?_⟩⟩
    · have hbase := (base_coprime (n-1)).symm
      rw [show n-1+1=n by omega] at hbase
      rw [exampleSeq, exampleSeq, if_neg (by omega : ¬ n ≤ 1),
        if_neg (by omega : ¬ n-1 ≤ 1)]
      exact (hbase.pow_left _).pow_right _
    · have he : base (n-2) = base n := by
        unfold base
        rw [show (n-2)%2 = n%2 by omega]
      have h₀ : base n ∣ exampleSeq n := by
        rw [exampleSeq, if_neg (by omega : ¬ n ≤ 1)]
        exact dvd_pow_self _ (by positivity)
      have h₁ : base n ∣ exampleSeq (n-2) := by
        rw [← he, exampleSeq, if_neg (by omega : ¬ n-2 ≤ 1)]
        exact dvd_pow_self _ (by positivity)
      have hpos := Nat.gcd_pos_of_pos_left (exampleSeq (n-2)) (exampleSeq_pos n)
      have hle := Nat.le_of_dvd hpos (Nat.dvd_gcd h₀ h₁)
      have hb := (base_bounds n).1
      omega

private theorem terms_length (k : ℕ) : (terms k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

private theorem prefix_extends (k : ℕ) :
    ∃ f : ℕ → ℕ, Good f ∧ ∀ i < k, f (i+1) = (terms k).getD i 0 := by
  induction k with
  | zero => exact ⟨exampleSeq, exampleSeq_good, fun i hi => (by omega : False).elim⟩
  | succ k ih =>
    let choices := {v : ℕ | ∃ f : ℕ → ℕ, Good f ∧
      (∀ i < k, f (i + 1) = (terms k).getD i 0) ∧ f (k + 1) = v}
    obtain ⟨f, hf, hf'⟩ := ih
    have hn : choices.Nonempty := ⟨f (k+1), f, hf, hf', rfl⟩
    obtain ⟨g, hg, hg', hgk⟩ := Nat.sInf_mem hn
    refine ⟨g, hg, fun i hi => ?_⟩
    change g (i+1) = (terms k ++ [sInf choices]).getD i 0
    by_cases hik : i < k
    · rw [List.getD, List.getElem?_append_left (by simpa [terms_length] using hik)]
      exact hg' i hik
    · have h : i = k := by omega
      subst i
      rw [List.getD, List.getElem?_append_right (by simp [terms_length]), terms_length]
      simpa using hgk

private theorem prime_dvd_of_shared {p q : ℕ} (hp : p.Prime) (h : 1 < p.gcd q) :
    p ∣ q := by
  rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p q) with h₁ | h₂
  · omega
  · rw [← h₂]
    exact Nat.gcd_dvd_right p q

private theorem prime_not_coprime_of_dvd {p x y : ℕ} (hp : p.Prime) (hx : p ∣ x)
    (hy : p ∣ y) : x.gcd y ≠ 1 := by
  intro h
  have hd := Nat.dvd_gcd hx hy
  rw [h] at hd
  have := Nat.dvd_one.mp hd
  have := hp.two_le
  omega

private theorem good_no_prime {f : ℕ → ℕ} (hf : Good f) (n : ℕ) (hn : 1 ≤ n) :
    ¬ (f n).Prime := by
  obtain ⟨hf1, hf2, hf3, hpos, hinj, hRule⟩ := hf
  by_cases hsmall : n ≤ 3
  · interval_cases n <;> simp [hf1, hf2, hf3] <;> decide
  have hne (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i ≠ j) : f i ≠ f j :=
    fun h => hij (hinj hi hj h)
  intro hp
  have hnow := hRule n (by omega)
  have hnext := hRule (n+1) (by omega)
  rw [show n+1-2=n-1 by omega, show n+1-1=n by omega] at hnext
  rcases lt_or_gt_of_ne (hne (n-2) (n-1) (by omega) (by omega) (by omega)) with h | h
  · have hdiv := prime_dvd_of_shared hp (hnow.2 h).2
    have hvle := Nat.le_of_dvd (hpos (n-2) (by omega)) hdiv
    have hvlt := hvle.trans_lt h
    have hdiv' := prime_dvd_of_shared hp (by
      rw [Nat.gcd_comm]
      exact (hnext.1 hvlt).1)
    have hvlw : f n < f (n+1) :=
      lt_of_le_of_ne (Nat.le_of_dvd (hpos _ (by omega)) hdiv')
        (hne n (n+1) hn (by omega) (by omega))
    have hafter := hRule (n+2) (by omega)
    rw [show n+2-2=n by omega, show n+2-1=n+1 by omega] at hafter
    have hdiv'' := prime_dvd_of_shared hp (by
      rw [Nat.gcd_comm]
      exact (hafter.2 hvlw).2)
    exact prime_not_coprime_of_dvd hp hdiv'' hdiv' (hafter.2 hvlw).1
  · have hdiv := prime_dvd_of_shared hp (hnow.1 h).1
    have hvlt : f n < f (n-1) :=
      lt_of_le_of_ne (Nat.le_of_dvd (hpos _ (by omega)) hdiv)
        (hne n (n-1) hn (by omega) (by omega))
    have hdiv' := prime_dvd_of_shared hp (by
      rw [Nat.gcd_comm]
      exact (hnext.1 hvlt).1)
    exact prime_not_coprime_of_dvd hp hdiv' hdiv (hnext.1 hvlt).2

theorem OMA.solution : OMA.R_oeis_a387759_R1.H1 := by
  intro m hm
  obtain ⟨n, hn, rfl⟩ := hm
  have hn' : 1 ≤ n := hn
  obtain ⟨f, hf, hmatch⟩ := prefix_extends n
  have h : f n = a n := by
    simpa [a, Nat.sub_add_cancel hn'] using hmatch (n-1) (by omega)
  rw [← h]
  exact ⟨hf.2.2.2.1 n hn', good_no_prime hf n hn'⟩
