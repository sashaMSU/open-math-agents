import OMAReductions.R_Erdos642_erdos_642_R2_H2_R1
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-! A dense finite graph contains a nonempty bipartite subgraph of large minimum degree. -/

open SimpleGraph Finset
open scoped Classical

namespace Erdos642DenseBipartite

/-- Retain the edges whose ends have different colors. -/
private def cut {V : Type*} (G : SimpleGraph V) (color : V → Bool) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ color u ≠ color v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩

/-- At a cut of maximum size, flipping a vertex cannot increase its crossing degree.
This local property and the degree-sum formula give the half-edge bound. -/
-- Compare the maximum-cut argument in the merged proof by @PrimordialAA:
-- https://github.com/lefttosolve2/open-math-agents/blob/06b2479b8d7425d154b2cfb6989d661267cf4e5e/proofs/Erdos642.erdos_642.variants.upper_bound_n_log_pow_eight.R1.H1.lean#L215-L350
private theorem exists_large_cut {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ color : V → Bool, G.edgeFinset.card ≤ 2 * (cut G color).edgeFinset.card := by
  classical
  obtain ⟨color, hmax⟩ := Finite.exists_max (fun c : V → Bool => (cut G c).edgeFinset.card)
  have hdegree (v : V) : G.degree v ≤ 2 * (cut G color).degree v := by
    let flipped : V → Bool := Function.update color v (!color v)
    have hkeep : (cut G flipped).deleteIncidenceSet v = (cut G color).deleteIncidenceSet v := by
      ext a b
      simp only [deleteIncidenceSet_adj, cut]
      by_cases ha : a = v <;> by_cases hb : b = v <;> simp [flipped, ha, hb]
    have hcard := hmax flipped
    have hbefore := (cut G color).card_edgeFinset_deleteIncidenceSet v
    have hafter := (cut G flipped).card_edgeFinset_deleteIncidenceSet v
    have hkeepCard : ((cut G flipped).deleteIncidenceSet v).edgeFinset.card =
        ((cut G color).deleteIncidenceSet v).edgeFinset.card := by
      simpa only [edgeFinset, ← Set.ncard_eq_toFinset_card'] using
        congrArg (fun J : SimpleGraph V => J.edgeSet.ncard) hkeep
    have hbound₁ := (cut G color).degree_le_card_edgeFinset v
    have hbound₂ := (cut G flipped).degree_le_card_edgeFinset v
    have hsplit : (cut G color).degree v + (cut G flipped).degree v = G.degree v := by
      have hflip (a b : Bool) : ((!a) ≠ b) ↔ ¬ (a ≠ b) := by
        cases a <;> cases b <;> decide
      have hcross : (cut G color).neighborFinset v =
          (G.neighborFinset v).filter (fun w => color v ≠ color w) := by
        ext w
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        rfl
      have hstay : (cut G flipped).neighborFinset v =
          (G.neighborFinset v).filter (fun w => ¬ (color v ≠ color w)) := by
        ext w
        by_cases hw : w = v
        · subst w; simp
        · simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
          change G.Adj v w ∧ flipped v ≠ flipped w ↔ G.Adj v w ∧ ¬ (color v ≠ color w)
          rw [show flipped v = !color v by simp [flipped],
            show flipped w = color w by simp [flipped, hw], hflip]
      simp only [← card_neighborFinset_eq_degree, hcross, hstay,
        Finset.card_filter_add_card_filter_not]
    omega
  have hsum : ∑ v : V, G.degree v ≤ ∑ v : V, 2 * (cut G color).degree v :=
    Finset.sum_le_sum fun v _ => hdegree v
  rw [← Finset.mul_sum, G.sum_degrees_eq_twice_card_edges,
    (cut G color).sum_degrees_eq_twice_card_edges] at hsum
  exact ⟨color, by omega⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/06b2479b8d7425d154b2cfb6989d661267cf4e5e/reductions/Erdos713.erdos_713.parts.ii.R1.H2.R1.H2.R1.H1.R1.lean#L383-L438 (via LTS Wiki)
theorem exists_min_deg_sub {W : Type*} [Fintype W] (H : SimpleGraph W) (d : ℕ)
    (hE : d * Fintype.card W < H.edgeFinset.card) :
    ∃ U : Finset W, U.Nonempty ∧ ∀ u ∈ U, d + 1 ≤ (U.filter (H.Adj u)).card := by
  have go : ∀ m : ℕ, ∀ U : Finset W, U.card = m →
      2 * d * U.card < ∑ u ∈ U, (U.filter (H.Adj u)).card →
      ∃ U' : Finset W, U'.Nonempty ∧ ∀ u ∈ U', d + 1 ≤ (U'.filter (H.Adj u)).card := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro U hcard hsum
      by_cases hall : ∀ u ∈ U, d + 1 ≤ (U.filter (H.Adj u)).card
      · have hne : U.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty.mp hemp] at hsum
          simp at hsum
        exact ⟨U, hne, hall⟩
      push Not at hall
      obtain ⟨u₀, hu₀, hdu₀⟩ := hall
      let U₁ := U.erase u₀
      have hcard1 : U₁.card + 1 = U.card := Finset.card_erase_add_one hu₀
      have hsum_drop : ∑ u ∈ U, (U.filter (H.Adj u)).card =
          (∑ u ∈ U₁, (U₁.filter (H.Adj u)).card) + 2 * (U.filter (H.Adj u₀)).card := by
        rw [← Finset.add_sum_erase U _ hu₀]
        have hper : ∀ u ∈ U₁, (U.filter (H.Adj u)).card =
            (U₁.filter (H.Adj u)).card + (if H.Adj u u₀ then 1 else 0) := by
          intro u _
          by_cases hadj : H.Adj u u₀
          · rw [if_pos hadj]
            have hmem : u₀ ∈ U.filter (H.Adj u) := Finset.mem_filter.mpr ⟨hu₀, hadj⟩
            have heq : (U.filter (H.Adj u)).erase u₀ = U₁.filter (H.Adj u) := by
              ext x; simp [U₁]; tauto
            rw [← heq, Finset.card_erase_add_one hmem]
          · rw [if_neg hadj, add_zero]
            congr 1; ext x
            simp only [U₁, Finset.mem_filter, Finset.mem_erase]
            exact ⟨fun ⟨hxU, hux⟩ => ⟨⟨fun h => hadj (h ▸ hux), hxU⟩, hux⟩, fun ⟨⟨_, hxU⟩, hux⟩ => ⟨hxU, hux⟩⟩
        rw [Finset.sum_congr rfl hper, Finset.sum_add_distrib]
        have hcnt : (∑ u ∈ U₁, if H.Adj u u₀ then 1 else 0) = (U.filter (H.Adj u₀)).card := by
          rw [← Finset.card_filter]
          congr 1; ext x
          simp only [U₁, Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨⟨_, hxU⟩, hxu⟩ => ⟨hxU, hxu.symm⟩,
            fun ⟨hxU, hux⟩ => ⟨⟨hux.ne.symm, hxU⟩, hux.symm⟩⟩
        rw [hcnt]; ring
      have hsum1 : 2 * d * U₁.card < ∑ u ∈ U₁, (U₁.filter (H.Adj u)).card := by
        rw [← hcard1, mul_add, mul_one] at hsum
        omega
      exact ih U₁.card (by omega) U₁ rfl hsum1
  apply go (Fintype.card W) Finset.univ Finset.card_univ
  have htot : ∑ u : W, (Finset.univ.filter (H.Adj u)).card = 2 * H.edgeFinset.card := by
    rw [← H.sum_degrees_eq_twice_card_edges]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← H.card_neighborFinset_eq_degree u]
    congr 1; ext x; simp [SimpleGraph.mem_neighborFinset]
  rw [Finset.card_univ, htot, mul_assoc]
  omega

end Erdos642DenseBipartite

/-- Take a cut retaining half the edges, then remove low-degree vertices. -/
theorem OMA.solution : OMA.R_Erdos642_erdos_642_R2_H2_R1.H1 := by
  classical
  intro d n G hG
  obtain ⟨color, hcut⟩ := Erdos642DenseBipartite.exists_large_cut G
  let C := Erdos642DenseBipartite.cut G color
  have hE : d * Fintype.card (Fin n) < C.edgeFinset.card := by
    rw [Set.ncard_eq_toFinset_card', ← SimpleGraph.edgeFinset, mul_assoc] at hG
    rw [Fintype.card_fin]
    change G.edgeFinset.card ≤ 2 * C.edgeFinset.card at hcut
    omega
  obtain ⟨S, hS, hmin⟩ := Erdos642DenseBipartite.exists_min_deg_sub C d hE
  let T : Set (Fin n) := S
  let : Fintype T := Subtype.fintype (· ∈ T)
  let e : Fin S.card ≃ T := (Fintype.equivFinOfCardEq (by simp [T])).symm
  let H : SimpleGraph (Fin S.card) := C.comap (fun u => (e u).val)
  let i : H ≃g C.induce T := ⟨e, Iff.rfl⟩
  let f : H →g G := ⟨fun u => (e u).val, fun h => h.1⟩
  refine ⟨S.card, H, f, Finset.card_pos.mpr hS, ?_, Subtype.val_injective.comp e.injective, ?_⟩
  · refine ⟨SimpleGraph.Coloring.mk (fun u => if color (e u).val then 1 else 0) ?_⟩
    intro u v huv
    have hne : color (e u).val ≠ color (e v).val := huv.2
    cases hu : color (e u).val <;> cases hv : color (e v).val <;> simp_all
  · intro u
    have hmap := congrArg Finset.card (C.map_neighborFinset_induce (s := T) (e u))
    have hi := i.degree_eq u
    change (C.induce T).degree (e u) = H.degree u at hi
    rw [Finset.card_map, card_neighborFinset_eq_degree] at hmap
    have heq : C.neighborFinset (e u).val ∩ T.toFinset = S.filter (C.Adj (e u).val) := by
      ext v; simp [T, and_comm]
    calc
      d + 1 ≤ (S.filter (C.Adj (e u).val)).card := hmin (e u).val (e u).property
      _ = (C.induce T).degree (e u) := (hmap.trans (congrArg Finset.card heq)).symm
      _ = H.degree u := hi
