import OMAReductions.R_mo_263889_R1

/-!
Arbitrarily large flag-transitive Steiner systems.

First complete a packing by assigning a fresh sixth point to each
uncovered five-set, iterating countably often. To extend symmetries
we glue copies along complete subspaces, then complete again.
-/

-- Credit: @sashaMSU
namespace FreeHexads
open Set
open OMA.S_mo_263889 (IsDesign aut)
variable {X : Type}


private abbrev Fam (X : Type) := Set (Set X)
private abbrev Five (X : Type) := {s : Set X // s.encard = 5}

private def Filled (V : Set X) (B : Fam X) : Prop :=
  ∀ s : Set X, s ⊆ V → s.encard = 5 → ∃ b ∈ B, s ⊆ b ∧ b ⊆ V

private structure Pack (V : Set X) (B : Fam X) : Prop where
  inside : ∀ b ∈ B, b ⊆ V
  size : ∀ b ∈ B, b.encard = 6
  uniq : ∀ {s b c : Set X}, s.encard = 5 → b ∈ B → c ∈ B → s ⊆ b → s ⊆ c → b = c

private theorem bounded {s : Set X} (hs : s.Finite) {V : ℕ → Set X}
    (hm : Monotone V) (h : ∀ x ∈ s, ∃ n, x ∈ V n) : ∃ n, s ⊆ V n := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0, empty_subset _⟩
  | @insert a s _ _ ih =>
    obtain ⟨n, hn⟩ := ih (fun x hx => h _ (mem_insert_of_mem _ hx))
    obtain ⟨m, hm'⟩ := h a (mem_insert _ _)
    exact ⟨max m n, insert_subset (hm (le_max_left _ _) hm') (hn.trans (hm (le_max_right _ _)))⟩

private theorem collect {V : ℕ → Set X} {W : Set X} (hv : Monotone V)
    (hi : ∀ n, V n ⊆ W) (he : ∀ x ∈ W, ∃ n, x ∈ V n)
    {B : ℕ → Fam X} (hb : Monotone B) (hp : ∀ n, Pack (V n) (B n))
    (hf : ∀ n, ∀ s : Set X, s ⊆ V n → s.encard = 5 → ∃ b ∈ B (n+1), s ⊆ b) :
    Pack W (⋃ n, B n) ∧ Filled W (⋃ n, B n) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro b h
    obtain ⟨n, hn⟩ := mem_iUnion.mp h
    exact ((hp n).inside b hn).trans (hi n)
  · intro b h
    obtain ⟨n, hn⟩ := mem_iUnion.mp h
    exact (hp n).size b hn
  · intro s b c hs h₁ h₂ hb' hc'
    obtain ⟨n, hn⟩ := mem_iUnion.mp h₁
    obtain ⟨m, hm⟩ := mem_iUnion.mp h₂
    exact (hp (max n m)).uniq hs (hb (le_max_left _ _) hn) (hb (le_max_right _ _) hm) hb' hc'
  · intro s h hs
    obtain ⟨n, hn⟩ := bounded (finite_of_encard_eq_coe (k := 5) hs) hv (fun x hx => he x (h hx))
    obtain ⟨b, h₁, h₂⟩ := hf n s hn hs
    exact ⟨b, mem_iUnion.mpr ⟨n+1, h₁⟩, h₂, ((hp _).inside b h₁).trans (hi _)⟩

-- Give each uncovered five-set a different new point.
private def grow (V : Set X) (B : Fam X) (f : Five X → X) : Fam X :=
  {b | b ∈ B ∨ ∃ s : Five X, s.val ⊆ V ∧ (¬ ∃ c ∈ B, s.val ⊆ c) ∧
    b = insert (f s) s.val}

private theorem grows {V W : Set X} {B : Fam X} (p : Pack V B)
    (h : V ⊆ W) {f : Five X → X} (inj : Function.Injective f)
    (new : ∀ s, f s ∈ W ∧ f s ∉ V) :
    Pack W (grow V B f) := by
  have old {s : Five X} {t : Set X} (ht : t.encard = 5) (hv : t ⊆ V)
      (hs : t ⊆ insert (f s) s.val) : t = s.val := by
    refine (finite_of_encard_eq_coe (k := 5) ht).eq_of_subset_of_encard_le ?_
      (by rw [ht, s.property])
    intro x hx
    rcases (mem_insert_iff.mp (hs hx)) with rfl | hm
    · exact ((new s).2 (hv hx)).elim
    · exact hm
  constructor
  · rintro b (hb | ⟨s, hs, _, rfl⟩)
    · exact (p.inside b hb).trans h
    · exact insert_subset (new s).1 (hs.trans h)
  · rintro b (hb | ⟨s, hs, _, rfl⟩)
    · exact p.size b hb
    · rw [encard_insert_of_notMem (fun he => (new s).2 (hs he)), s.property]
      norm_num
  · rintro t b c ht (hb | ⟨s, hs, ns, rfl⟩) (hc | ⟨u, hu, nu, rfl⟩) tb tc
    · exact p.uniq ht hb hc tb tc
    · exact (nu ⟨b, hb, (old ht (tb.trans (p.inside _ hb)) tc) ▸ tb⟩).elim
    · exact (ns ⟨c, hc, (old ht (tc.trans (p.inside _ hc)) tb) ▸ tc⟩).elim
    · by_cases hv : t ⊆ V
      · have : s = u := Subtype.ext ((old ht hv tb).symm.trans (old ht hv tc))
        rw [this]
      · obtain ⟨x, hx, hn⟩ := Set.not_subset.mp hv
        have h₁ := (mem_insert_iff.mp (tb hx)).resolve_right (fun he => hn (hs he))
        have h₂ := (mem_insert_iff.mp (tc hx)).resolve_right (fun he => hn (hu he))
        rw [inj (h₁.symm.trans h₂)]

private theorem complete {V : ℕ → Set X} {W : Set X} (hv : Monotone V)
    (hi : ∀ n, V n ⊆ W) (he : ∀ x ∈ W, ∃ n, x ∈ V n)
    (f : ℕ → Five X → X) (inj : ∀ n, Function.Injective (f n))
    (new : ∀ n s, f n s ∈ V (n+1) ∧ f n s ∉ V n)
    {C : Fam X} (hc : Pack (V 0) C) :
    ∃ B, C ⊆ B ∧ Pack W B ∧ Filled W B := by
  let B : ℕ → Fam X := Nat.rec (motive := fun _ => Fam X) C (fun n D => grow (V n) D (f n))
  have hb : Monotone B := monotone_nat_of_le_succ (fun _ _ h => Or.inl h)
  have hp (n) : Pack (V n) (B n) := by
    induction n with
    | zero => exact hc
    | succ n ih => exact grows ih (hv (Nat.le_succ n)) (inj n) (new n)
  refine ⟨⋃ n, B n, subset_iUnion B 0, collect hv hi he hb hp ?_⟩
  intro n s h hs
  rcases Classical.em (∃ b : Set X, b ∈ B n ∧ s ⊆ b) with hcov | hcov
  · obtain ⟨b, h₁, h₂⟩ := hcov
    exact ⟨b, hb (Nat.le_succ _) h₁, h₂⟩
  · exact ⟨insert (f n ⟨s, hs⟩) s, Or.inr ⟨⟨s, hs⟩, h, hcov, rfl⟩, subset_insert _ _⟩

private structure Carries (B C : Fam X) (D : Set X) (f : X → X) : Prop where
  inj : InjOn f D
  maps : ∀ b ∈ B, b ⊆ D → f '' b ∈ C

private theorem closed_image {D : Set X} {B C : Fam X} {f : X → X}
    (h : Carries B C D f) (full : Filled D B) : Filled (f '' D) C := by
  intro s hs he
  obtain ⟨t, ht, rfl⟩ := subset_image_iff.mp hs
  rw [(h.inj.mono ht).encard_image] at he
  obtain ⟨b, hb, sub, hD⟩ := full _ ht he
  exact ⟨_, h.maps b hb hD, image_mono sub, image_mono hD⟩

private theorem reflect [Nonempty X] {D W : Set X} {B C : Fam X} {f : X → X}
    (h : Carries B C D f) (full : Filled D B) (p : Pack W C) :
    Carries C B (f '' D) (Function.invFunOn f D) := by
  constructor
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
    rw [h.inj.leftInvOn_invFunOn hx, h.inj.leftInvOn_invFunOn hy] at e
    rw [e]
  · intro c hc hsub
    obtain ⟨s, hs, he⟩ := exists_subset_encard_eq (s := c) (k := 5)
      (by rw [p.size c hc]; norm_num)
    obtain ⟨t, ht, rfl⟩ := subset_image_iff.mp (hs.trans hsub)
    have h5 := he
    rw [(h.inj.mono ht).encard_image] at h5
    obtain ⟨b, hb, sub, hD⟩ := full _ ht h5
    rw [p.uniq he hc (h.maps _ hb hD) hs (image_mono sub), h.inj.invFunOn_image hD]
    exact hb

private def copyBlocks (B : Fam X) (f : X → X) : Fam X :=
  (fun b => f '' b) '' B

private theorem copy_pack {V : Set X} {B : Fam X} {f : X → X}
    (p : Pack V B) (inj : InjOn f V) : Pack (f '' V) (copyBlocks B f) := by
  constructor
  · rintro _ ⟨b, hb, rfl⟩
    exact image_mono (p.inside _ hb)
  · rintro _ ⟨b, hb, rfl⟩
    rw [(inj.mono (p.inside _ hb)).encard_image, p.size _ hb]
  · rintro s _ _ he ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩ h₁ h₂
    obtain ⟨t, ht, rfl⟩ := subset_image_iff.mp h₁
    have hV := ht.trans (p.inside b hb)
    rw [(inj.mono hV).encard_image] at he
    rw [p.uniq he hb hc ht ((inj.image_subset_image_iff hV (p.inside c hc)).mp h₂)]

-- Two copies can meet off the original space only if they have the
-- same label. Every five-set in an overlap is completed in the overlap.
private theorem glue {I : Type} {V W : Set X} {B : Fam X} (p : Pack V B)
    (hVW : V ⊆ W) (f : I → X → X) (inj : ∀ i, InjOn (f i) V)
    (into : ∀ i, MapsTo (f i) V W)
    (separate : ∀ i j x, x ∈ f i '' V → x ∈ f j '' V → x ∉ V → i = j)
    (meet : ∀ i, ∃ D ⊆ V, Filled D B ∧ Carries B B D (f i) ∧
        ∀ x ∈ V, f i x ∈ V → x ∈ D) :
    Pack W (B ∪ ⋃ i, copyBlocks B (f i)) := by
  have cp (i : I) := copy_pack p (inj i)
  have old {s b : Set X} (hs : s.encard = 5) (hv : s ⊆ V) (i : I)
      (hb : b ∈ copyBlocks B (f i)) (hsb : s ⊆ b) : b ∈ B := by
    obtain ⟨D, hd, full, h, hback⟩ := meet i
    obtain ⟨t, ht, rfl⟩ := subset_image_iff.mp (hsb.trans ((cp i).inside b hb))
    have htD : t ⊆ D := fun x hx => hback _ (ht hx) (hv ⟨x, hx, rfl⟩)
    have he := hs
    rw [((inj i).mono ht).encard_image] at he
    obtain ⟨c, hc, sub, hD⟩ := full _ htD he
    have hc' : f i '' c ∈ copyBlocks B (f i) := ⟨c, hc, rfl⟩
    rw [(cp i).uniq hs hb hc' hsb (image_mono sub)]
    exact h.maps _ hc hD
  constructor
  · rintro b (hb|hb)
    · exact (p.inside b hb).trans hVW
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hb
      exact ((cp i).inside b hi).trans (into i).image_subset
  · rintro b (hb|hb)
    · exact p.size b hb
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hb
      exact (cp i).size b hi
  · intro s b c he hb hc tb tc
    by_cases hv : s ⊆ V
    · have orig {a : Set X} (ha : a ∈ B ∪ ⋃ i, copyBlocks B (f i)) (h : s ⊆ a) : a ∈ B := by
        rcases ha with ha|ha
        · exact ha
        obtain ⟨i, hi⟩ := mem_iUnion.mp ha
        exact old he hv i hi h
      exact p.uniq he (orig hb tb) (orig hc tc) tb tc
    · obtain ⟨x, hx, hn⟩ := Set.not_subset.mp hv
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hb.resolve_left (fun h => hn (p.inside _ h (tb hx))))
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hc.resolve_left (fun h => hn (p.inside _ h (tc hx))))
      obtain rfl := separate i j x ((cp i).inside _ hi (tb hx)) ((cp j).inside _ hj (tc hx)) hn
      exact (cp i).uniq he hi hj tb tc

private abbrev Key (X : Type) := (Fin 6 → X) × (Fin 6 → X)
private def Active (B : Fam X) (k : Key X) : Prop :=
  Function.Injective k.1 ∧ range k.1 ∈ B ∧ Function.Injective k.2 ∧ range k.2 ∈ B

private theorem Active.rev {B : Fam X} {k : Key X} (h : Active B k) : Active B k.swap :=
  ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩

private theorem Active.mono {B C : Fam X} {k : Key X} (h : Active B k) (s : B ⊆ C) :
    Active C k := ⟨h.1, s h.2.1, h.2.2.1, s h.2.2.2⟩

-- A closed part on which a requested map has already been prescribed.
private structure Seed (V : Set X) (B : Fam X) (k : Key X) where
  D : Set X
  f : X → X
  sub : D ⊆ V
  full : Filled D B
  good : Carries B B D f
  into : MapsTo f D V
  hit : Active B k → ∀ i, k.1 i ∈ D ∧ f (k.1 i) = k.2 i

private theorem initial {V : Set X} {B : Fam X} (p : Pack V B) (k : Key X) :
    Nonempty (Seed V B k) := by
  by_cases h : Active B k
  · let f := k.2 ∘ Function.invFun k.1
    have eq (i) : f (k.1 i) = k.2 i := congrArg k.2 (Function.leftInverse_invFun h.1 i)
    have h₁ := p.inside _ h.2.1
    have h₂ := p.inside _ h.2.2.2
    refine ⟨⟨range k.1, f, h₁, ?_, ⟨?_, ?_⟩, ?_, fun _ i => ⟨mem_range_self i, eq i⟩⟩⟩
    · exact fun _ s _ => ⟨_, h.2.1, s, Subset.rfl⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ he
      rw [eq, eq] at he
      rw [h.2.2.1 he]
    · intro b hb hsub
      have beq := (finite_of_encard_eq_coe (k := 6) (p.size _ hb)).eq_of_subset_of_encard_le
        hsub (by rw [p.size _ h.2.1, p.size _ hb])
      have img : f '' range k.1 = range k.2 := by
        ext y
        constructor
        · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
          exact ⟨i, (eq i).symm⟩
        · rintro ⟨i, rfl⟩
          exact ⟨_, mem_range_self i, eq i⟩
      rw [beq, img]
      exact h.2.2.2
    · rintro _ ⟨i, rfl⟩
      rw [eq]
      exact h₂ (mem_range_self i)
  · refine ⟨⟨∅, id, empty_subset _, ?_, ⟨Function.injective_id.injOn, ?_⟩,
      fun _ h => h.elim, fun ha => (h ha).elim⟩⟩
    · intro s hs he
      rw [subset_empty_iff.mp hs, encard_empty] at he
      norm_num at he
    · intro b hb _
      rwa [image_id]

private theorem backwards [Nonempty X] {V W : Set X} {B C : Fam X}
    (p : Pack V B) (q : Pack W C) (full : Filled V B) (vw : V ⊆ W) (bc : B ⊆ C)
    (k : Key X) (hk : Active B k) (f : X → X) (h : Carries B C V f)
    (hw : MapsTo f V W) (hit : ∀ i, f (k.2 i) = k.1 i) :
    ∃ r : Seed W C k, ∀ x ∈ V, f x ∈ r.D ∧ r.f (f x) = x := by
  let g := Function.invFunOn f V
  have inv := reflect h full q
  have l (x) (hx : x ∈ V) : f x ∈ f '' V ∧ g (f x) = x :=
    ⟨⟨x, hx, rfl⟩, h.inj.leftInvOn_invFunOn hx⟩
  refine ⟨⟨f '' V, g, hw.image_subset, closed_image h full, ⟨inv.inj, ?_⟩, ?_, ?_⟩, l⟩
  · exact fun b hb sub => bc (inv.maps b hb sub)
  · rintro _ ⟨x, hx, rfl⟩
    rw [(l x hx).2]
    exact vw hx
  · intro _ i
    rw [← hit i]
    exact l _ (p.inside _ hk.2.2.2 (mem_range_self _))

private theorem spread {V W : Set X} {B : Fam X} (p : Pack V B)
    (r : ∀ k : Key X, Seed V B k) (sub : V ⊆ W) (fresh : Key X × X ↪ X)
    (free : ∀ y, fresh y ∈ W ∧ fresh y ∉ V) :
    ∃ (C : Fam X) (f : Key X → X → X), B ⊆ C ∧ Pack W C ∧
      ∀ k, Carries B C V (f k) ∧ MapsTo (f k) V W ∧ EqOn (f k) (r k).f (r k).D := by
  classical
  let f (k : Key X) (x : X) := if x ∈ (r k).D then (r k).f x else fresh (k, x)
  have old (k : Key X) : EqOn (f k) (r k).f (r k).D := fun _ h => if_pos h
  have back (k : Key X) (x : X) (hx : f k x ∈ V) : x ∈ (r k).D := by
    by_contra e
    rw [show f k x = fresh (k,x) from if_neg e] at hx
    exact (free _).2 hx
  have off (k : Key X) (x : X) (hx : f k x ∉ V) : f k x = fresh (k,x) := by
    apply if_neg
    exact fun h => hx ((old k h).symm ▸ (r k).into h)
  have inj (k) : InjOn (f k) V := by
    intro x _ y _ e
    by_cases h : f k x ∈ V
    · have h₁ := back k x h
      have h₂ := back k y (e ▸ h)
      rw [old k h₁, old k h₂] at e
      exact (r k).good.inj h₁ h₂ e
    · have h' : f k y ∉ V := e ▸ h
      rw [off k x h, off k y h'] at e
      exact (congrArg Prod.snd (fresh.injective e))
  have into (k) : MapsTo (f k) V W := by
    intro x _
    by_cases h : f k x ∈ V
    · exact sub h
    · rw [off k x h]
      exact (free _).1
  refine ⟨B ∪ ⋃ k, copyBlocks B (f k), f, subset_union_left, glue p sub f inj into ?_ ?_, ?_⟩
  · rintro i j _ ⟨x, _, rfl⟩ ⟨y, _, e⟩ hn
    have h' : f j y ∉ V := e.symm ▸ hn
    rw [off j y h', off i x hn] at e
    exact congrArg Prod.fst (fresh.injective e.symm)
  · intro k
    refine ⟨_, (r k).sub, (r k).full, ⟨(inj k).mono (r k).sub, ?_⟩, fun x _ => back k x⟩
    intro b hb h
    rw [image_congr (fun _ hx => old k (h hx))]
    exact (r k).good.maps _ hb h
  · intro k
    refine ⟨⟨inj k, ?_⟩, into k, old k⟩
    exact fun b hb _ => Or.inr (mem_iUnion.mpr ⟨k, b, hb, rfl⟩)

-- The first coordinate counts extensions of symmetries and the second
-- counts rounds of free completion inside a single extension.
private abbrev Space (A : Type) := ℕ × ℕ × A
variable {A : Type}

private def level (A : Type) (n : ℕ) : Set (Space A) := {x | x.1 < n}
private def tier (A : Type) (n m : ℕ) : Set (Space A) :=
  {x | x.1 < n ∨ (x.1 = n ∧ x.2.1 ≤ m)}

private theorem levels (A : Type) : Monotone (level A) :=
  fun _ _ h _ hx => lt_of_lt_of_le hx h

private theorem slots (A : Type) [Infinite A] :
    Nonempty ((Key (Space A) × Space A) ↪ A) ∧ Nonempty (Five (Space A) ↪ A) := by
  classical
  have ha := Cardinal.aleph0_le_mk A
  have h (T : Type) [Infinite T] : Cardinal.mk (ℕ × T) = Cardinal.mk T := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_nat]
    exact Cardinal.aleph0_mul_eq (Cardinal.aleph0_le_mk T)
  have he : Cardinal.mk (Space A) = Cardinal.mk A := (h (ℕ × A)).trans (h A)
  have hf : Cardinal.mk (Fin 6 → Space A) = Cardinal.mk A := by
    rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, he, Cardinal.mk_fin]
    exact Cardinal.power_nat_eq ha (by decide : 1 ≤ 6)
  constructor
  · apply (Cardinal.le_def _ _).mp
    unfold Key
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, he,
      Cardinal.mk_prod, Cardinal.lift_id, hf,
      Cardinal.mul_eq_self ha, Cardinal.mul_eq_self ha]
  · let code (s : Five (Space A)) := (finite_of_encard_eq_coe (k := 5) s.property).toFinset
    have hc : Function.Injective code := by
      intro s t e
      have hv : (↑(code s) : Set (Space A)) = ↑(code t) := congrArg _ e
      exact Subtype.ext (by simpa [code] using hv)
    apply (Cardinal.le_def _ _).mp
    exact (Cardinal.mk_le_of_injective hc).trans
      ((Cardinal.mk_finset_of_infinite (Space A)).trans he).le

private structure Stage (A : Type) (n : ℕ) where
  B : Fam (Space A)
  pack : Pack (level A n) B
  full : Filled (level A n) B
  seed : ∀ k : Key (Space A), Seed (level A n) B k

private noncomputable def start (A : Type) : Stage A 0 := by
  have p : Pack (level A 0) ∅ := ⟨fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim⟩
  refine ⟨∅, p, ?_, fun k => (initial p k).some⟩
  intro s hs he
  have h : s = ∅ := subset_empty_iff.mp (fun x hx => (Nat.not_lt_zero _ (hs hx)).elim)
  rw [h, encard_empty] at he
  norm_num at he

private structure Link {n : ℕ} (S : Stage A n) (T : Stage A (n+1)) where
  f : Key (Space A) → Space A → Space A
  sub : S.B ⊆ T.B
  carries : ∀ k, Carries S.B T.B (level A n) (f k)
  into : ∀ k, MapsTo (f k) (level A n) (level A (n+1))
  agrees : ∀ k, EqOn (f k) (S.seed k).f (S.seed k).D
  back : ∀ k, Active S.B k → ∀ x ∈ level A n,
    f k x ∈ (T.seed k.swap).D ∧ (T.seed k.swap).f (f k x) = x

private theorem advance [Infinite A] {n : ℕ} (S : Stage A n) :
    ∃ T : Stage A (n+1), Nonempty (Link S T) := by
  classical
  have : Nonempty A := Infinite.nonempty A
  obtain ⟨⟨a⟩, ⟨b⟩⟩ := slots A
  let fresh : Key (Space A) × Space A ↪ Space A :=
    ⟨fun y => (n, 0, a y), fun _ _ h => a.injective (congrArg (fun z : Space A => z.2.2) h)⟩
  have ht : level A n ⊆ tier A n 0 := fun _ h => Or.inl h
  obtain ⟨C, f, sc, pc, hf⟩ := spread S.pack S.seed ht fresh
    (fun _ => ⟨Or.inr ⟨rfl, le_rfl⟩, lt_irrefl n⟩)
  have hm : Monotone (tier A n) := by
    intro i j hij x hx
    exact hx.imp id (fun h => ⟨h.1, h.2.trans hij⟩)
  have hi (m) : tier A n m ⊆ level A (n+1) := by
    intro x h
    change x.1 < n ∨ x.1 = n ∧ x.2.1 ≤ m at h
    change x.1 < n + 1
    omega
  have he (x : Space A) (hx : x ∈ level A (n+1)) : ∃ m, x ∈ tier A n m := by
    change x.1 < n + 1 at hx
    exact ⟨x.2.1, (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx)).imp_right fun h => ⟨h, le_rfl⟩⟩
  let tag (m : ℕ) (s : Five (Space A)) : Space A := (n, m+1, b s)
  have hinj (m) : Function.Injective (tag m) :=
    fun _ _ h => b.injective (congrArg (fun z : Space A => z.2.2) h)
  have hnew (m s) : tag m s ∈ tier A n (m+1) ∧ tag m s ∉ tier A n m :=
    ⟨Or.inr ⟨rfl, le_rfl⟩, fun h => (Nat.not_succ_le_self m) ((h.resolve_left (lt_irrefl n)).2)⟩
  obtain ⟨B, cb, pb, fb⟩ := complete hm hi he tag hinj hnew pc
  have carry (k) : Carries S.B B (level A n) (f k) :=
    ⟨(hf k).1.inj, fun _ h t => cb ((hf k).1.maps _ h t)⟩
  have into (k) : MapsTo (f k) (level A n) (level A (n+1)) :=
    fun _ hx => hi 0 ((hf k).2.1 hx)
  have seeds (k : Key (Space A)) : ∃ r : Seed (level A (n+1)) B k,
      Active S.B k → ∀ x ∈ level A n, f k.swap x ∈ r.D ∧ r.f (f k.swap x) = x := by
    by_cases h : Active S.B k
    · obtain ⟨r, hr⟩ := backwards S.pack pb S.full (levels A (Nat.le_succ n))
        (sc.trans cb) k h _ (carry k.swap) (into k.swap) (fun i => by
          obtain ⟨hx, hy⟩ := (S.seed k.swap).hit h.rev i
          exact ((hf _).2.2 hx).trans hy)
      exact ⟨r, fun _ => hr⟩
    · exact ⟨(initial pb k).some, fun h' => (h h').elim⟩
  choose seed hseed using seeds
  exact ⟨⟨B, pb, fb, seed⟩, ⟨⟨f, sc.trans cb, carry, into, fun k => (hf k).2.2,
    fun k h => hseed k.swap h.rev⟩⟩⟩

private theorem tower (A : Type) [Infinite A] :
    ∃ S : ∀ n, Stage A n, Nonempty (∀ n, Link (S n) (S (n+1))) := by
  let next {n : ℕ} (T : Stage A n) := (advance T).choose
  let S : ∀ n, Stage A n := Nat.rec (motive := Stage A) (start A) (fun _ T => next T)
  exact ⟨S, ⟨fun n => (advance (S n)).choose_spec.some⟩⟩

variable {S : ∀ n, Stage A n}

private theorem increasing (L : ∀ n, Link (S n) (S (n+1))) :
    Monotone (fun n => (S n).B) :=
  monotone_nat_of_le_succ (fun n => (L n).sub)

private theorem universal (L : ∀ n, Link (S n) (S (n+1))) :
    Pack univ (⋃ n, (S n).B) ∧ Filled univ (⋃ n, (S n).B) := by
  refine collect (levels A) (fun _ => subset_univ _) (fun x _ => ⟨x.1+1, Nat.lt_succ_self _⟩)
    (increasing L) (fun n => (S n).pack) ?_
  intro n s hs he
  obtain ⟨b, hb, sub, _⟩ := (S n).full _ hs he
  exact ⟨_, (L n).sub hb, sub⟩

-- Alternating the two orientations extends the maps in both directions.
private theorem inverse_step (L : ∀ n, Link (S n) (S (n+1))) {n : ℕ} {k : Key (Space A)}
    (hk : Active (S n).B k) {x : Space A} (hx : x ∈ level A n) :
    (L (n+1)).f k.swap ((L n).f k x) = x := by
  obtain ⟨h, e⟩ := (L n).back k hk _ hx
  exact ((L (n+1)).agrees k.swap h).trans e

private theorem stabilize (L : ∀ n, Link (S n) (S (n+1))) {n : ℕ} {k : Key (Space A)}
    (hk : Active (S n).B k) :
    ∃ g : Space A → Space A, ∀ t : ℕ, EqOn g ((L (n + 2*t)).f k) (level A (n + 2*t)) := by
  have step (m : ℕ) (hm : n ≤ m) (x : Space A) (hx : x ∈ level A m) :
      (L (m+2)).f k x = (L m).f k x := by
    have act := hk.mono (increasing L hm)
    have e := inverse_step L (act.rev.mono (L m).sub) ((L m).into k hx)
    rw [inverse_step L act hx] at e
    exact e
  have same (t u : ℕ) (htu : t ≤ u) (x : Space A) (hx : x ∈ level A (n + 2*t)) :
      (L (n + 2*u)).f k x = (L (n + 2*t)).f k x := by
    induction u, htu using Nat.le_induction with
    | base => rfl
    | succ u hu ih =>
      rw [show n + 2*(u+1) = n + 2*u + 2 by omega,
          step _ (by omega) _ (levels A (by omega : n + 2*t ≤ n + 2*u) hx), ih]
  refine ⟨fun x => (L (n + 2*(x.1+1))).f k x, ?_⟩
  intro t x hx
  have he : x ∈ level A (n + 2*(x.1+1)) := by change x.1 < _; omega
  exact (same _ (max (x.1+1) t) (le_max_left _ _) x he).symm.trans
    (same _ _ (le_max_right _ _) x hx)

private theorem limit_maps (L : ∀ n, Link (S n) (S (n+1))) {n : ℕ} {k : Key (Space A)}
    {g : Space A → Space A}
    (h : ∀ t : ℕ, EqOn g ((L (n + 2*t)).f k) (level A (n + 2*t)))
    {b : Set (Space A)} (hb : b ∈ ⋃ i, (S i).B) : g '' b ∈ ⋃ i, (S i).B := by
  obtain ⟨m, hm⟩ := mem_iUnion.mp hb
  have i : m ≤ n + 2*m := by omega
  have sub := ((S m).pack.inside b hm).trans (levels A i)
  rw [image_congr (fun _ hx => h m (sub hx))]
  exact mem_iUnion.mpr ⟨_, ((L _).carries _).maps _ (increasing L i hm) sub⟩

private theorem symmetry (L : ∀ n, Link (S n) (S (n+1))) {n : ℕ} {k : Key (Space A)}
    (hk : Active (S n).B k) :
    ∃ e ∈ aut (⋃ i, (S i).B), ∀ j, e (k.1 j) = k.2 j := by
  obtain ⟨g, hg⟩ := stabilize L hk
  obtain ⟨f, hf⟩ := stabilize L (hk.rev.mono (L n).sub)
  have left (x : Space A) : f (g x) = x := by
    let t := x.1+1
    have hx : x ∈ level A (n+2*t) := by change x.1 < _; unfold t; omega
    have h := hf t
    rw [show n+1+2*t = n+2*t+1 by omega] at h
    rw [hg t hx, h ((L _).into k hx)]
    exact inverse_step L (hk.mono (increasing L (by omega))) hx
  have right (x : Space A) : g (f x) = x := by
    let t := x.1+1
    have hx : x ∈ level A (n+1+2*t) := by change x.1 < _; unfold t; omega
    have h := hg (t+1)
    rw [show n+2*(t+1) = n+1+2*t+1 by omega] at h
    rw [hf t hx, h ((L _).into k.swap hx)]
    exact inverse_step L (hk.rev.mono (increasing L (by omega))) hx
  let e : Equiv.Perm (Space A) := ⟨g, f, left, right⟩
  refine ⟨e, ?_, ?_⟩
  · change (fun b => g '' b) '' (⋃ i, (S i).B) = ⋃ i, (S i).B
    apply Subset.antisymm
    · rintro _ ⟨b, hb, rfl⟩
      exact limit_maps L hg hb
    · intro b hb
      refine ⟨f '' b, limit_maps L hf hb, ?_⟩
      change g '' (f '' b) = b
      rw [Set.image_image]
      simp only [right, Set.image_id']
  · intro j
    obtain ⟨hx, he⟩ := ((S n).seed k).hit hk j
    exact (hg 0 (((S n).seed k).sub hx)).trans (((L n).agrees k hx).trans he)

private theorem label {b : Set X} (hb : b.encard = 6) {x : X} (hx : x ∈ b) :
    ∃ u : Fin 6 → X, Function.Injective u ∧ range u = b ∧ u 0 = x := by
  have : Finite ↥b := Set.finite_coe_iff.mpr (finite_of_encard_eq_coe (k := 6) hb)
  obtain ⟨e⟩ := Finite.card_eq.mp (show Nat.card (Fin 6) = Nat.card ↥b by
    rw [Nat.card_coe_set_eq, Set.ncard_def, hb]
    simp)
  let a := e.symm ⟨x, hx⟩
  let r := (Equiv.swap 0 a).trans e
  refine ⟨fun i => (r i : X), Subtype.val_injective.comp r.injective, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact (r i).property
    · intro hy
      obtain ⟨i, hi⟩ := r.surjective ⟨y, hy⟩
      exact ⟨i, congrArg Subtype.val hi⟩
  · simp [r, a]

private theorem design (A : Type) [Infinite A] : ∃ B : Fam (Space A), IsDesign B := by
  obtain ⟨S, ⟨L⟩⟩ := tower A
  obtain ⟨p, full⟩ := universal L
  let B := ⋃ i, (S i).B
  refine ⟨B, ?_, p.size, ?_, ?_⟩
  · rw [Set.infinite_univ.encard_eq]
    exact ENat.natCast_lt_top 6
  · intro s hs
    obtain ⟨b, hb, hsb, _⟩ := full _ (subset_univ s) hs
    exact ⟨b, ⟨hb, hsb⟩, fun _ h => p.uniq hs h.1 hb h.2 hsb⟩
  · intro b hb x hx c hc y hy
    obtain ⟨u, hu, eu, h0⟩ := label (p.size b hb) hx
    obtain ⟨v, hv, ev, h1⟩ := label (p.size c hc) hy
    obtain ⟨n, hn⟩ := mem_iUnion.mp hb
    obtain ⟨m, hm⟩ := mem_iUnion.mp hc
    have act : Active (S (max n m)).B (u, v) := by
      exact ⟨hu, eu.symm ▸ increasing L (le_max_left n m) hn,
        hv, ev.symm ▸ increasing L (le_max_right n m) hm⟩
    obtain ⟨e, he, hit⟩ := symmetry L act
    change ∀ j, e (u j) = v j at hit
    refine ⟨e, he, by rw [← h0, ← h1, hit], ?_⟩
    rw [← eu, ← ev]
    ext z
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, (hit i).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, mem_range_self i, hit i⟩

end FreeHexads

theorem OMA.solution : OMA.R_mo_263889_R1.H4 := by
  intro c
  let A := ℕ × Set c.out
  let j : Set c.out → FreeHexads.Space A := fun s => (0, 0, 0, s)
  have inj : Function.Injective j :=
    fun _ _ h => congrArg (fun x : FreeHexads.Space A => x.2.2.2) h
  obtain ⟨B, hB⟩ := FreeHexads.design A
  refine ⟨_, B, hB, lt_of_lt_of_le ?_ (Cardinal.mk_le_of_injective inj)⟩
  rw [Cardinal.mk_set, Cardinal.mk_out]
  exact Cardinal.cantor c
