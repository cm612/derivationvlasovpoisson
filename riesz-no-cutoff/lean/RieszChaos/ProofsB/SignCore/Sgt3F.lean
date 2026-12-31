module

public import RieszChaos.ProofsB.SignCore.Sgt3E
public import RieszChaos.ProofsB.SignCore.Sgt2

/-! # T3, measurability and the count of forests by outer labels (prefix `sgt3`). -/

@[expose] public section
open Finset MeasureTheory
open scoped ENNReal

namespace RieszChaos.ProofsB

variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} {lam : ι → Finset (Fin N)}

theorem sgt3_sgtW_meas {Ω : Type} [MeasurableSpace Ω]
    (hd : ∀ e e', e ≠ e' → Disjoint (lam e) (lam e')) {w : Ω → Sym2 (Fin N) → ℝ}
    (hw : ∀ e, Measurable fun x => w x e) (e : Sym2 (ι ⊕ SgtOut lam)) :
    Measurable fun x => sgtW lam (w x) e := by
  induction e using Sym2.ind with
  | mk a b =>
    by_cases hab : a = b
    · subst hab
      have h0 : (fun x => sgtW lam (w x) s(a, a)) = fun _ => (0 : ℝ) := by
        funext x
        simp [sgtW]
      rw [h0]
      exact measurable_const
    · have h1 : (fun x => sgtW lam (w x) s(a, b)) = fun x =>
          ∑ e' : Sym2 (Fin N), if sgtPr lam e' = s(a, b) then w x e' else 0 := by
        funext x
        exact sgtW_eq hd hab
      rw [h1]
      exact Finset.measurable_sum _ fun e' _ => sgt_meas_ite _ (hw e')

open scoped Classical in
theorem sgt3_mem_verts {L : Type} [Fintype L] (T : Finset (Sym2 (ι ⊕ L)))
    (v : ι ⊕ L) (e : Sym2 (ι ⊕ L)) (he : e ∈ T) (hv : v ∈ e) : v ∈ sgwVerts T := by
  have key : ∃ e' ∈ T, v ∈ e' := ⟨e, he, hv⟩
  unfold sgwVerts
  convert (Finset.mem_filter (s := Finset.univ) (p := fun v : ι ⊕ L => ∃ e' ∈ T, v ∈ e')).2
    ⟨Finset.mem_univ v, key⟩ using 2

open scoped Classical in
/-- The forests whose outer-label set is `S` lie among the edges with outer ends in `S`. -/
theorem sgt3_count_F (Q : Finpartition (Finset.univ : Finset ι)) (K : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (hNc : (N : ℝ) * c ≤ 1) :
    ∑ T ∈ Finset.univ.filter (fun T : Finset (Sym2 (ι ⊕ SgtOut lam)) => SgwForest Q K T),
      ENNReal.ofReal c ^ (sgtO lam T).card ≤
        2 ^ ((Fintype.card ι + K) ^ 2) * ((K : ℝ≥0∞) + 1) := by
  set F := Finset.univ.filter (fun T : Finset (Sym2 (ι ⊕ SgtOut lam)) => SgwForest Q K T) with hF
  have hmaps : ∀ T ∈ F, sgtO lam T ∈ Finset.univ.filter (fun S : Finset (SgtOut lam) => S.card ≤ K) := by
    intro T hT
    rw [hF, mem_filter] at hT
    have hTK : T.card ≤ K := hT.2.1
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    have h2 : 2 * (sgtO lam T).card + ∑ E ∈ Q.parts.filter (fun E => 2 ≤ E.card), E.card
        ≤ 2 * T.card := by
      unfold sgtO
      convert sgt_edges Q K T hT.2
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ S ∈ Finset.univ.filter (fun S : Finset (SgtOut lam) => S.card ≤ K),
      ∑ T ∈ F.filter (fun T => sgtO lam T = S), ENNReal.ofReal c ^ (sgtO lam T).card ≤
        2 ^ ((Fintype.card ι + K) ^ 2) * ENNReal.ofReal c ^ S.card := by
    intro S hS
    have hSK : S.card ≤ K := (mem_filter.1 hS).2
    rw [Finset.sum_congr rfl (fun T hT => by rw [(mem_filter.1 hT).2])]
    rw [Finset.sum_const, nsmul_eq_mul]
    set X := Finset.univ.filter (fun e : Sym2 (ι ⊕ SgtOut lam) =>
      ∀ v ∈ e, ∀ p : SgtOut lam, v = Sum.inr p → p ∈ S) with hX
    have hsub : F.filter (fun T => sgtO lam T = S) ⊆ X.powerset := by
      intro T hT
      rw [mem_filter, hF, mem_filter] at hT
      rw [Finset.mem_powerset]
      intro e he
      rw [hX, mem_filter]
      refine ⟨mem_univ _, fun v hv p hp => ?_⟩
      have hpv : Sum.inr p ∈ sgwVerts T := sgt3_mem_verts T _ e he (by rw [← hp]; exact hv)
      have hpS : p ∈ sgtO lam T := mem_filter.2 ⟨mem_univ _, hpv⟩
      rw [hT.2] at hpS
      exact hpS
    have hX' : X.card ≤ (Fintype.card ι + K) ^ 2 :=
      (sgt3_card_X S).trans (Nat.pow_le_pow_left (Nat.add_le_add_left hSK _) 2)
    have hcardle : ((F.filter (fun T => sgtO lam T = S)).card : ℝ≥0∞) ≤
        2 ^ ((Fintype.card ι + K) ^ 2) := by
      have h1 : (F.filter (fun T => sgtO lam T = S)).card ≤ 2 ^ ((Fintype.card ι + K) ^ 2) := by
        refine (Finset.card_le_card hsub).trans ?_
        rw [Finset.card_powerset]
        exact Nat.pow_le_pow_right (by norm_num) hX'
      exact_mod_cast h1
    gcongr
  calc _ ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (SgtOut lam) => S.card ≤ K),
        2 ^ ((Fintype.card ι + K) ^ 2) * ENNReal.ofReal c ^ S.card := Finset.sum_le_sum hfib
    _ = 2 ^ ((Fintype.card ι + K) ^ 2) * ∑ S ∈ Finset.univ.filter (fun S : Finset (SgtOut lam) => S.card ≤ K),
        ENNReal.ofReal c ^ S.card := by rw [Finset.mul_sum]
    _ ≤ 2 ^ ((Fintype.card ι + K) ^ 2) * ((K : ℝ≥0∞) + 1) := by
        gcongr
        exact sgt3_layer_sum hc hNc K

end RieszChaos.ProofsB
