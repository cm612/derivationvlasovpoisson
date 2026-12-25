module
public import ChaosF.Section6.Proofs.StagedTerminal
public import RepulsiveChaos.Step.Exterior.Bernstein
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical ChaosF.S6
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

theorem far_fibre_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (Y : Ω → ℝ) (hY : Measurable Y) (b B : ℝ) (hb : 0 < b) (hB : 0 ≤ B)
    (h0 : ∀ x, 0 ≤ Y x) (h1 : ∀ x, Y x ≤ b) (hmean : ∫ x,Y x ∂μ ≤ B) (t : ℝ) :
    (Measure.pi fun _ : Fin n => μ) {z | b*t+2*n*B ≤ ∑ i, Y (z i)} ≤ ENNReal.ofReal (Real.exp (-t)) := by
  have hprod (S : Finset (Fin n)) :
      ∫ z : Fin n → Ω, ∏ i ∈ S, Y (z i) ∂(Measure.pi fun _ : Fin n => μ) ≤ ∏ _i ∈ S, B := by
    let f := fun (i : Fin n) x => if i∈S then Y x else 1
    have he (z : Fin n → Ω) : ∏ i∈S, Y (z i) = ∏ i, f i (z i) := by
      simp [f,Finset.prod_filter]
    simp_rw [he]
    rw [integral_fintype_prod_eq_prod]
    have hr : (∏ _i ∈ S, B) = ∏ i : Fin n, if i∈S then B else 1 := by
      simp [Finset.prod_filter]
    rw [hr]
    apply Finset.prod_le_prod₀
    · intro i _
      apply integral_nonneg
      intro x
      unfold f
      split_ifs
      · exact h0 x
      · norm_num
    · intro i _
      unfold f
      split_ifs
      · exact hmean
      · simp
  have hh := staged_terminal_tail (Measure.pi fun _ : Fin n => μ) (fun i (z : Fin n → Ω) => Y (z i)) b hb
    (fun i => hY.comp (measurable_pi_apply i)) (fun _ z => h0 _) (fun _ z => h1 _) (fun _ => B) (fun _ => hB) hprod t
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc] using hh

theorem far_all_rows {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (Y : Ω → Ω → ℝ) (hYm : Measurable (Function.uncurry Y)) (b B : ℝ)
    (hb : 0 < b) (hB : 0 ≤ B) (h0 : ∀ x z, 0 ≤ Y x z) (h1 : ∀ x z, Y x z ≤ b)
    (hmean : ∀ x, ∫ z,Y x z ∂μ ≤ B) (t : ℝ) :
    ∃ G : Set (Fin (n+1) → Ω), MeasurableSet G ∧
      (Measure.pi fun _ : Fin (n+1) => μ) Gᶜ ≤ (n+1:ℕ)*ENNReal.ofReal (Real.exp (-t)) ∧
      ∀ z∈G, ∀ i, ∑ j ∈ Finset.univ.erase i, Y (z i) (z j) < b*t+2*n*B := by
  let E : Set (Ω × (Fin n → Ω)) := {x | b*t+2*n*B ≤ ∑ j, Y x.1 (x.2 j)}
  have hE : MeasurableSet E := measurableSet_le measurable_const (Finset.measurable_sum _ fun j _ =>
    hYm.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)))
  have hfib (x : Ω) : (Measure.pi fun _ : Fin n => μ) (Prod.mk x ⁻¹' E) ≤ ENNReal.ofReal (Real.exp (-t)) :=
    far_fibre_tail μ n (Y x) (hYm.comp (measurable_const.prodMk measurable_id)) b B hb hB (h0 x) (h1 x) (hmean x) t
  let A := fun i : Fin (n+1) => {z : Fin (n+1) → Ω | (z i,fun k => z (i.succAbove k)) ∈ E}
  have hA (i : Fin (n+1)) : MeasurableSet (A i) := hE.preimage ((measurable_pi_apply i).prodMk
    (measurable_pi_iff.mpr fun k => measurable_pi_apply _))
  have hprob (i : Fin (n+1)) : (Measure.pi fun _ : Fin (n+1) => μ) (A i) ≤ ENNReal.ofReal (Real.exp (-t)) :=
    RepulsiveChaos.pi_fibre_le μ i E hE _ hfib
  refine ⟨(⋃ i,A i)ᶜ,(MeasurableSet.iUnion hA).compl,?_,?_⟩
  · rw [compl_compl]
    refine (measure_iUnion_fintype_le _ _).trans ?_
    have hh := Finset.sum_le_sum (fun i (_ : i∈(univ : Finset (Fin (n+1)))) => hprob i)
    simpa using hh
  · intro z hz i
    have hi : z ∉ A i := fun ha => hz (mem_iUnion.mpr ⟨i,ha⟩)
    have hh : ∑ j : Fin n, Y (z i) (z (i.succAbove j)) < b*t+2*n*B := lt_of_not_ge hi
    rw [show (univ : Finset (Fin (n+1))).erase i = univ.filter (fun j => j≠i) by ext j; simp,RepulsiveChaos.sum_filter_ne_eq]
    simpa using hh
end ChaosF.Proofs
