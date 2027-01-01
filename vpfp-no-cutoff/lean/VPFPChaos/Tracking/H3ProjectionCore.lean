module

public import VPFPChaos.Tracking.Interface.H3
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Block H3: Hölder projection core for the weighted marginals

This file records the measure-preserving splitting of the phase coordinates
`Fin k × Fin j ≃ Fin (k + j)` and the weighted Hölder estimate obtained after
projecting the last `j` variables.  The estimate is the exact quantitative form
of the Hölder step: the dual weight in the `j` exterior variables is
`w^{⊗ j}` from the interface, and the exterior exponential decay of
`w^{⊗ j}` appears as a positive exponential moment in the first factor.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- The inverse spatial weight `∏ ⟨x_i⟩^{-m}` on `j` phases. -/
noncomputable def trkH3_invW (m : ℝ) (j : ℕ) (y : Fin j → Phase) : ℝ :=
  ∏ i : Fin j, (1 + ‖(y i).1‖ ^ 2) ^ (-(m / 2))

/-- The additional kinetic factor `exp(λ (q - 1) ∑ |v_i|²)` of the exterior
variables in the weighted Hölder step. -/
noncomputable def trkH3_extraKin (lamStar : ℝ) (q : ℕ) (j : ℕ) (y : Fin j → Phase) : ℝ :=
  Real.exp (lamStar * ((q : ℝ) - 1) * ∑ i : Fin j, ‖(y i).2‖ ^ 2)

/-- `Fin.append` is measurable for the phase coordinates. -/
lemma trkH3_append_measurable (k j : ℕ) :
    Measurable (fun p : (Fin k → Phase) × (Fin j → Phase) => Fin.append p.1 p.2) :=
  (Fin.appendHomeomorph (X := Phase) k j).continuous.measurable

/-- `Fin.append` preserves the product Lebesgue measure. -/
lemma trkH3_measurePreserving_append (k j : ℕ) :
    MeasurePreserving (fun p : (Fin k → Phase) × (Fin j → Phase) => Fin.append p.1 p.2)
      ((volume : Measure (Fin k → Phase)).prod (volume : Measure (Fin j → Phase)))
      (volume : Measure (Fin (k + j) → Phase)) := by
  haveI hPhaseSF : SigmaFinite (volume : Measure Phase) := inferInstance
  haveI hkSF : SigmaFinite (volume : Measure (Fin k → Phase)) := by
    rw [volume_pi]; infer_instance
  haveI hjSF : SigmaFinite (volume : Measure (Fin j → Phase)) := by
    rw [volume_pi]; infer_instance
  haveI hkjSF : SigmaFinite (volume : Measure (Fin (k + j) → Phase)) := by
    rw [volume_pi]; infer_instance
  let e : (Fin k → Phase) × (Fin j → Phase) ≃ᵐ (Fin (k + j) → Phase) :=
    (Fin.appendHomeomorph (X := Phase) k j).toMeasurableEquiv
  have he : (fun p : (Fin k → Phase) × (Fin j → Phase) => Fin.append p.1 p.2) = e := rfl
  rw [he]
  refine ⟨e.measurable, ?_⟩
  have hvol : (volume : Measure (Fin (k + j) → Phase)) =
      Measure.pi (fun _ : Fin (k + j) => (volume : Measure Phase)) := volume_pi
  rw [hvol]
  refine (Measure.pi_eq (μ := fun _ : Fin (k+j) => (volume : Measure Phase))
    (μ' := Measure.map e
      ((volume : Measure (Fin k → Phase)).prod (volume : Measure (Fin j → Phase)))) ?_).symm
  intro s hs
  rw [e.map_apply]
  have hpre : e ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi (fun i : Fin k => s (Fin.castAdd j i))) ×ˢ
        (Set.univ.pi (fun i : Fin j => s (Fin.natAdd k i))) := by
    ext p
    constructor
    · intro hp
      constructor
      · intro i _
        have h := hp (Fin.castAdd j i) trivial
        have hep : e p = Fin.append p.1 p.2 := rfl
        rw [hep] at h
        simpa [Fin.append_left] using h
      · intro i _
        have h := hp (Fin.natAdd k i) trivial
        have hep : e p = Fin.append p.1 p.2 := rfl
        rw [hep] at h
        simpa [Fin.append_right] using h
    · intro hp l _
      have hep : e p = Fin.append p.1 p.2 := rfl
      rw [hep]
      have hl : l.val < k + j := l.isLt
      by_cases hlt : l.val < k
      · have hlc : l = Fin.castAdd j ⟨l.val, hlt⟩ := by
          ext; simp
        have h' : Fin.append p.1 p.2 (Fin.castAdd j ⟨l.val, hlt⟩) ∈
            s (Fin.castAdd j ⟨l.val, hlt⟩) := by
          rw [Fin.append_left]
          exact hp.1 ⟨l.val, hlt⟩ trivial
        rw [show l = Fin.castAdd j ⟨l.val, hlt⟩ from hlc]
        exact h'
      · have hge : k ≤ l.val := le_of_not_gt hlt
        let i : Fin j := ⟨l.val - k, by omega⟩
        have hln : l = Fin.natAdd k i := by
          ext; simp [i]; omega
        have h' : Fin.append p.1 p.2 (Fin.natAdd k i) ∈ s (Fin.natAdd k i) := by
          rw [Fin.append_right]
          exact hp.2 i trivial
        rw [show l = Fin.natAdd k i from hln]
        exact h'
  rw [hpre, Measure.prod_prod]
  have hkvol : (volume : Measure (Fin k → Phase)) =
      Measure.pi (fun _ : Fin k => (volume : Measure Phase)) := volume_pi
  have hjvol : (volume : Measure (Fin j → Phase)) =
      Measure.pi (fun _ : Fin j => (volume : Measure Phase)) := volume_pi
  rw [hkvol, hjvol]
  rw [Measure.pi_pi, Measure.pi_pi]
  exact (Fin.prod_univ_add (fun i : Fin (k+j) => (volume : Measure Phase) (s i))).symm

/-- Fubini splitting along `Fin.append`. -/
lemma trkH3_lintegral_append (k j : ℕ) (f : (Fin (k + j) → Phase) → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ w : Fin (k + j) → Phase, f w ∂(volume : Measure (Fin (k + j) → Phase))) =
      ∫⁻ z : Fin k → Phase,
        ∫⁻ y : Fin j → Phase, f (Fin.append z y) ∂(volume : Measure (Fin j → Phase))
        ∂(volume : Measure (Fin k → Phase)) := by
  haveI hPhaseSF : SigmaFinite (volume : Measure Phase) := inferInstance
  haveI hjSF : SigmaFinite (volume : Measure (Fin j → Phase)) := by
    rw [volume_pi]; infer_instance
  let μk : Measure (Fin k → Phase) := volume
  let μj : Measure (Fin j → Phase) := volume
  let μkj : Measure (Fin (k + j) → Phase) := volume
  have hmp : MeasurePreserving (fun p : (Fin k → Phase) × (Fin j → Phase) =>
      Fin.append p.1 p.2) (μk.prod μj) μkj := trkH3_measurePreserving_append k j
  have h1 : (∫⁻ w : Fin (k + j) → Phase, f w ∂μkj) =
      ∫⁻ p : (Fin k → Phase) × (Fin j → Phase), f (Fin.append p.1 p.2) ∂(μk.prod μj) :=
    (hmp.lintegral_comp' hf.aemeasurable).symm
  rw [h1]
  exact lintegral_prod _ (hf.comp (trkH3_append_measurable k j)).aemeasurable

/-- The spatial weight splits along `Fin.append`. -/
lemma trkH3_Wcal_append (m : ℝ) (q k j : ℕ) (z : Fin k → Phase) (y : Fin j → Phase) :
    Interface.trkH3_Wcal m q (k + j) (Fin.append z y) =
      Interface.trkH3_Wcal m q k z * Interface.trkH3_Wcal m q j y := by
  unfold Interface.trkH3_Wcal
  rw [Fin.prod_univ_add (fun i : Fin (k + j) =>
    (1 + ‖(Fin.append z y i).1‖ ^ 2) ^ (m * ((q : ℝ) - 1) / 2))]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fin.append_left]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fin.append_right]

/-- A finite product of nonnegative reals commutes with a real power. -/
lemma trkH3_real_prod_rpow {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      rw [Real.mul_rpow (hf a (by simp))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))]
      rw [ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- The `q`-th weighted dual weight has the inverse spatial weight times the
exterior kinetic exponential. -/
lemma trkH3_Wcal_inv_eq (m : ℝ) (q j : ℕ) (hq2 : 2 ≤ q) (y : Fin j → Phase) :
    (Interface.trkH3_Wcal m q j y) ^ (-(1 / ((q : ℝ) - 1)) : ℝ) =
      trkH3_invW m j y := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hden : ((q : ℝ) - 1) ≠ 0 := by linarith
  unfold Interface.trkH3_Wcal trkH3_invW
  have hbase_pos : ∀ i : Fin j, 0 < 1 + ‖(y i).1‖ ^ 2 := fun i => by positivity
  have hprod_pos : 0 < ∏ i : Fin j, (1 + ‖(y i).1‖ ^ 2) ^ (m * ((q : ℝ) - 1) / 2) :=
    Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hbase_pos i) _
  have hprod_rpow : (∏ i : Fin j, (1 + ‖(y i).1‖ ^ 2) ^ (m * ((q : ℝ) - 1) / 2))
      ^ (-(1 / ((q : ℝ) - 1)) : ℝ) =
      ∏ i : Fin j, ((1 + ‖(y i).1‖ ^ 2) ^ (m * ((q : ℝ) - 1) / 2))
        ^ (-(1 / ((q : ℝ) - 1)) : ℝ) := by
    simpa using (trkH3_real_prod_rpow (Finset.univ : Finset (Fin j))
      (f := fun i : Fin j => (1 + ‖(y i).1‖ ^ 2) ^ (m * ((q : ℝ) - 1) / 2))
      (fun i _ => Real.rpow_nonneg (hbase_pos i).le _) (-(1 / ((q : ℝ) - 1))))
  rw [hprod_rpow]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hb : 0 < 1 + ‖(y i).1‖ ^ 2 := hbase_pos i
  rw [← Real.rpow_mul hb.le]
  congr 1
  field_simp [hden]


/-- The spatial weight `trkH3_Wcal` is continuous in the phase variables. -/
lemma trkH3_Wcal_continuous (m : ℝ) (q k : ℕ) :
    Continuous (Interface.trkH3_Wcal m q k) := by
  unfold Interface.trkH3_Wcal
  refine continuous_finsetProd Finset.univ (fun i _ => ?_)
  have hbase : Continuous (fun z : Phase => 1 + ‖(z).1‖ ^ 2) := by fun_prop
  exact (hbase.comp (continuous_apply i)).rpow_const fun z =>
    Or.inl (by
      have hpos : (0 : ℝ) < 1 + ‖(z i).1‖ ^ 2 := by positivity
      simpa [Function.comp_apply] using ne_of_gt hpos)

/-- The exterior kinetic factor is continuous. -/
lemma trkH3_extraKin_continuous (lamStar : ℝ) (q j : ℕ) :
    Continuous (trkH3_extraKin lamStar q j) := by
  unfold trkH3_extraKin
  refine Real.continuous_exp.comp ?_
  refine continuous_const.mul ?_
  exact continuous_finsetSum Finset.univ fun i _ => (continuous_norm.comp (by fun_prop : Continuous fun y : Fin j → Phase => (y i).2)).pow 2

/-- `q` and `q / (q - 1)` are Hölder conjugate for `q ≥ 2`. -/
lemma trkH3_holderConjugate_q {q : ℕ} (hq2 : 2 ≤ q) :
    ((q : ℝ)).HolderConjugate ((q : ℝ) / ((q : ℝ) - 1)) := by
  rw [Real.holderConjugate_iff]
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hden : ((q : ℝ) - 1) ≠ 0 := by linarith
  constructor
  · exact hq1
  · field_simp [hden, hq1.ne']
    ring

/-- The single-variable weight `trkH3_w` is strictly positive. -/
lemma trkH3_w_pos (m lamStar : ℝ) (z : Phase) : 0 < Interface.trkH3_w m lamStar z := by
  unfold Interface.trkH3_w
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

/-- The product weight `trkH3_wtensor` is strictly positive. -/
lemma trkH3_wtensor_pos (m lamStar : ℝ) (j : ℕ) (y : Fin j → Phase) :
    0 < Interface.trkH3_wtensor m lamStar j y := by
  unfold Interface.trkH3_wtensor
  exact Finset.prod_pos fun i _ => trkH3_w_pos m lamStar (y i)

/-- The product weight is continuous in the phase variables. -/
lemma trkH3_wtensor_continuous (m lamStar : ℝ) (j : ℕ) :
    Continuous (Interface.trkH3_wtensor m lamStar j) := by
  unfold Interface.trkH3_wtensor Interface.trkH3_w
  refine continuous_finsetProd Finset.univ (fun i _ => ?_)
  have hx : Continuous (fun z : Phase => (1 + ‖z.1‖ ^ 2) ^ (-(m / 2))) := by
    have hbase : Continuous (fun z : Phase => 1 + ‖z.1‖ ^ 2) := by fun_prop
    exact hbase.rpow_const fun z => Or.inl (by
      have hpos : (0 : ℝ) < 1 + ‖z.1‖ ^ 2 := by positivity
      exact ne_of_gt hpos)
  have hv : Continuous (fun z : Phase => Real.exp (-(lamStar * ‖z.2‖ ^ 2))) :=
    Real.continuous_exp.comp (by fun_prop)
  exact (hx.mul hv).comp (continuous_apply i)

/-- The product weight is measurable in the phase variables. -/
lemma trkH3_wtensor_measurable (m lamStar : ℝ) (j : ℕ) :
    Measurable (Interface.trkH3_wtensor m lamStar j) :=
  (trkH3_wtensor_continuous m lamStar j).measurable

/-- The weighted Hölder identity `w^{-(q-1)} = Wcal_j · exp(λ(q-1)∑|v|²)`. -/
lemma trkH3_wtensor_rpow_neg_eq (m lamStar : ℝ) (q j : ℕ) (y : Fin j → Phase) :
    (Interface.trkH3_wtensor m lamStar j y) ^ (-((q : ℝ) - 1) : ℝ) =
      Interface.trkH3_Wcal m q j y * trkH3_extraKin lamStar q j y := by
  have hwt_pos := trkH3_wtensor_pos m lamStar j y
  have hprod_rpow := trkH3_real_prod_rpow (Finset.univ : Finset (Fin j))
    (f := fun i : Fin j => Interface.trkH3_w m lamStar (y i))
    (fun i _ => (trkH3_w_pos m lamStar (y i)).le) (-((q : ℝ) - 1))
  have h1 : (Interface.trkH3_wtensor m lamStar j y) ^ (-((q : ℝ) - 1) : ℝ) =
      ∏ i : Fin j, (Interface.trkH3_w m lamStar (y i)) ^ (-((q : ℝ) - 1) : ℝ) := by
    unfold Interface.trkH3_wtensor
    simpa using hprod_rpow
  have hsingle : ∀ i : Fin j,
      (Interface.trkH3_w m lamStar (y i)) ^ (-((q : ℝ) - 1) : ℝ) =
        (1 + ‖(y i).1‖ ^ 2) ^ (m * ((q : ℝ) - 1) / 2) *
          Real.exp (lamStar * ((q : ℝ) - 1) * ‖(y i).2‖ ^ 2) := by
    intro i
    unfold Interface.trkH3_w
    have hb : 0 < 1 + ‖(y i).1‖ ^ 2 := by positivity
    have hexp : 0 < Real.exp (-(lamStar * ‖(y i).2‖ ^ 2)) := Real.exp_pos _
    rw [Real.mul_rpow (Real.rpow_nonneg hb.le _) hexp.le]
    have ha : ((1 + ‖(y i).1‖ ^ 2) ^ (-(m / 2))) ^ (-((q : ℝ) - 1) : ℝ) =
        (1 + ‖(y i).1‖ ^ 2) ^ (m * ((q : ℝ) - 1) / 2) := by
      rw [← Real.rpow_mul hb.le]
      congr 1
      ring
    have hE : (Real.exp (-(lamStar * ‖(y i).2‖ ^ 2))) ^ (-((q : ℝ) - 1) : ℝ) =
        Real.exp (lamStar * ((q : ℝ) - 1) * ‖(y i).2‖ ^ 2) := by
      rw [← Real.exp_mul]
      congr 1
      ring
    rw [ha, hE]
  rw [h1]
  simp_rw [hsingle]
  rw [Finset.prod_mul_distrib]
  unfold Interface.trkH3_Wcal trkH3_extraKin
  rw [Finset.mul_sum, Real.exp_sum]

end VPFPChaos.Tracking.H3
