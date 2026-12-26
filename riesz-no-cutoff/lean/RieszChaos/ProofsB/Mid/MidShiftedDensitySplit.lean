module
public import RieszChaos.ProofsB.Mid.MidShiftedForceSplit
public import RieszChaos.ProofsB.Mid.MidRawShiftedResidual
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
/-- The two translated differences in the actual shifted residual.
Both are evaluated at v_i+A/N, not at the unshifted velocity. -/
noncomputable def midShiftedGDiff {N : ℕ} (p : Phase → Phase → ℝ) (A : Phase → Phase → Pos)
    (X : Config N) (i j k : Fin N) (sourceJ : Bool) : Pos →L[ℝ]ℝ :=
  let ip := ((X i).1,(X i).2+(N:ℝ)⁻¹•A (X i) (X k))
  if sourceJ then
    fderiv ℝ (fun v : Pos=>p ip ((X j).1,v)) (X j).2-fderiv ℝ (fun v : Pos=>p (X i) ((X j).1,v)) (X j).2
  else
    fderiv ℝ (fun v : Pos=>p (ip.1,v) (X j)) ip.2-fderiv ℝ (fun v : Pos=>p ((X i).1,v) (X j)) (X i).2

/-- The eleven unnormalized physical density components, with
coefficient a=1/N placed directly before each force term.
Complementary fourth labels stay distinct and centered.
The three mutual terms are the exact two soft cutoffs and slow part. -/
noncomputable def midShiftedDensityParts {N : ℕ} (α c B ν : ℝ) (χ : ℝ → ℝ) (f : ℝ → Phase → ℝ) (s : ℝ)
    (p : Phase → Phase → ℝ) (A : Phase → Phase → Pos) (F : Phase → Phase → ℝ) (U : Phase → Phase → Pos)
    (X : Config N) (i j k : Fin N) : Fin 11 → ℝ :=
  let a := (N:ℝ)⁻¹
  let ip := ((X i).1,(X i).2+a•A (X i) (X k))
  let E (m : Fin N) := rieszField α f s (position (X m))
  let K (m n : Fin N) := rieszKernel α (position (X m)-position (X n))
  let Δ (m : Fin N) := rieszAcceleration α X m-E m
  let g := fderiv ℝ (fun v : Pos=>p (ip.1,v) (X j)) ip.2
  let di := midShiftedGDiff p A X i j k false
  let dj := midShiftedGDiff p A X i j k true
  let DA := fderiv ℝ (fun v : Pos=>A ((X i).1,v) (X k)) (X i).2 (Δ i)+
      fderiv ℝ (fun v : Pos=>A (X i) ((X k).1,v)) (X k).2 (Δ k)
  ![F ip (X j)-F (X i) (X j),
    -(fderiv ℝ (fun x : Pos=>p (x,ip.2) (X j)) ip.1 (a•A (X i) (X k))),
    a*g (U (X i) (X k)),
    a*g DA,
    a*(∑ m∈univ \ {i,j,k},di (K i m-E i)),
    a*(∑ m∈univ \ {i,j,k},dj (K j m-E j)),
    a*di (K i j-3•E i+∫ y,midAnnulusRaw α χ c B ν (X i) y ∂(vlasovMeasure f s)),
    a*dj (K j i+K j k-3•E j),
    a*di (regularisedKernel α χ B ((X i).1-(X k).1)),
    a*di (χ (‖(X i).1-(X k).1‖/c)•rieszKernel α ((X i).1-(X k).1)),
    a*di (χ (‖(X i).2-(X k).2‖/ν)•midAnnulusSpace α χ c B ((X i).1-(X k).1))]

/-- Pointwise exact decomposition of the shifted density into its
eleven manuscript pieces, with the pair and complement terms
already reindexed in the preceding theorem. -/
theorem mid_shifted_density_split {N : ℕ} {α T c B ν : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} (hframe : IsVlasovFrame α T f Φ) (hc : 0<c) (hcB : c≤B)
    {s : ℝ} (hs : s∈profileTimeInterval T)
    (p : Phase → Phase → ℝ) (A : Phase → Phase → Pos) (F : Phase → Phase → ℝ) (U : Phase → Phase → Pos)
    (X : Config N) (i j k : Fin N) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    midShiftedResidualDensity α f s p A F U (centredKernel α f χ B c ν Φ s s) X i j k=
      ∑ m : Fin 11,midShiftedDensityParts α c B ν χ f s p A F U X i j k m := by
  let di := midShiftedGDiff p A X i j k false
  let dj := midShiftedGDiff p A X i j k true
  have H := mid_shifted_force_split (χ:=χ) (ν:=ν) hframe hc hcB hs X i j k hij hik hjk di dj
  dsimp only at H
  unfold midShiftedResidualDensity
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,midShiftedDensityParts,Matrix.cons_val_zero,Matrix.cons_val_succ]
  unfold di dj midShiftedGDiff at H
  simp only [Bool.false_eq_true,if_false,if_true] at H
  rw [Finset.sum_add_distrib] at H
  simp only [midShiftedGDiff,Bool.false_eq_true,if_false,if_true,map_add]
  simp only [position,map_add] at H ⊢
  linear_combination H
end RieszChaos.ProofsB
