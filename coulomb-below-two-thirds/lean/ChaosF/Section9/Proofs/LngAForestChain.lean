module

public import ChaosF.Section9.Proofs.LngASecondaryMass

/-! # Enlarging a bounded tree to a chain of launch boxes -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 Set MeasureTheory Classical
open scoped ENNReal

def lngA_ftree (m₀ N : ℕ) (S : Set (Pos × Phase)) (s : ℕ) :
    Set (Pos × (Fin (s+1) → Phase)) :=
  {p | (p.1,p.2 0) ∈ S ∧ ∀ j : Fin s, (p.2 j.castSucc,p.2 j.succ) ∈ lngA_B (2*m₀) N}

lemma lngA_ftree_meas (m₀ N : ℕ) (S : Set (Pos × Phase)) (hS : MeasurableSet S) (s : ℕ) :
    MeasurableSet (lngA_ftree m₀ N S s) := by
  unfold lngA_ftree
  have h (i : Fin (s+1)) : Measurable (fun p : Pos × (Fin (s+1) → Phase) => p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  change MeasurableSet (((fun p : Pos × (Fin (s+1) → Phase) => (p.1,p.2 0)) ⁻¹' S) ∩
    {p | ∀ j : Fin s, (p.2 j.castSucc,p.2 j.succ) ∈ lngA_B (2*m₀) N})
  refine (hS.preimage (measurable_fst.prodMk (h 0))).inter ?_
  simp only [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro j
  have hb : MeasurableSet (lngA_B (2*m₀) N) := lngA_box_measurable _ _
  exact hb.preimage ((h j.castSucc).prodMk (h j.succ))

lemma lngA_ftree_mem {m₀ N s : ℕ} {S : Set (Pos × Phase)} {v : Pos} {y : Fin (s+1) → Phase}
    (h : (v,y 0) ∈ S) (hy : ∀ j : Fin s, (y 0,y j.succ) ∈ lngA_B m₀ N) :
    (v,y) ∈ lngA_ftree m₀ N S s := by
  have hbox (j : Fin (s+1)) : (y 0,y j) ∈ lngA_B m₀ N := by
    refine Fin.cases ?_ hy j
    simp only [lngA_B,mem_ofPred_eq,sub_self,norm_zero]
    unfold sc
    constructor <;> positivity
  refine ⟨h,fun j => ?_⟩
  have htriangle (x z w : Pos) {R : ℝ} (hx : ‖x-z‖ ≤ (m₀ : ℝ)*R)
      (hw : ‖x-w‖ ≤ (m₀ : ℝ)*R) : ‖z-w‖ ≤ ((2*m₀ : ℕ) : ℝ)*R := by
    push_cast
    rw [norm_sub_rev] at hx
    exact (norm_sub_le_norm_sub_add_norm_sub z x w).trans (by linarith only [hx,hw])
  exact ⟨htriangle _ _ _ (hbox j.castSucc).1 (hy j).1,htriangle _ _ _ (hbox j.castSucc).2 (hy j).2⟩

lemma lngA_ftree_bound {m₀ N : ℕ} (ν : Measure Phase) [IsProbabilityMeasure ν]
    (S : Set (Pos × Phase)) (hS : MeasurableSet S) (a b : ℝ≥0∞)
    (ha : ∀ v, ν {z | (v,z) ∈ S} ≤ a)
    (hb : ∀ z, ν {y | (z,y) ∈ lngA_B (2*m₀) N} ≤ b) (s : ℕ) (v : Pos) :
    Measure.pi (fun _ : Fin (s+1) => ν) {y | (v,y) ∈ lngA_ftree m₀ N S s} ≤ a * b ^ s := by
  have hm : MeasurableSet {z | (v,z) ∈ S} := hS.preimage (measurable_const.prodMk measurable_id)
  have hB : MeasurableSet (lngA_B (2*m₀) N) := lngA_box_measurable _ _
  refine (gg_chain_mean ν s _ hm (fun _ => lngA_B (2*m₀) N) (fun _ => hB) (fun _ => b)
    (fun _ => hb)).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  gcongr
  exact ha v

end ChaosF.Proofs
