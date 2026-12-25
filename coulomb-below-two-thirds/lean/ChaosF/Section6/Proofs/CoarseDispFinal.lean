module
public import ChaosF.Section6.Proofs.CoarseDispBias
public import ChaosF.Section6.Proofs.CoarseDispTime
public import ChaosF.Section6.Proofs.CoarseDispGridEvent

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset ChaosF.S6 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

noncomputable def coarseDispRow (F : Pred) (N : ℕ) (s t : ℝ) (Z : Config N) (i j : Fin N) : Pos :=
  ∑ k ∈ (univ.erase i).erase j, coarseDispPrimitive F N s t (Z i) (Z k) - coarseFieldPrimitive F N s t (Z i)

/-- Removing one further label after the conditional all-centre signed
test costs only one primitive cap. Compare the mean to the actual field,
including the missing self mass. -/
theorem coarseDispRow_bound {F : Pred} {N : ℕ} (s t : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf a : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hP : P.Ok) (hpad : scTau N ≤ pad/2)
    (hsmall : Cf*scTau N^2 ≤ 1/8) (hscale : 2*Cf*scTau N*(4*scYv N) ≤ (4*scUv N)/4)
    (ht : t ∈ F.hor N) (μ : Measure Phase) [IsProbabilityMeasure μ] (D : ℝ) (hD : 0≤D) (hDsmall : D*scRf N≤1)
    (hlo : ENNReal.ofReal (1-D*scRf N) • RepulsiveChaos.markLaw F.E.f s ≤ μ)
    (hhi : μ ≤ ENNReal.ofReal (1+D*scRf N) • RepulsiveChaos.markLaw F.E.f s)
    (Z : Config N) (i j : Fin N)
    (hcenter : ‖coarseCenteredRow F N s t μ Z i‖ ≤ coarseDispTarget N/6)
    (hb : coarseDispB Bs N ≤ coarseDispTarget N/100)
    (hbias : scTau N^2*coarseBiasSize N Bs D Cf cf ≤ coarseDispTarget N/100)
    (hself : charge N*scTau N^2*Cf ≤ coarseDispTarget N/100) :
    ‖coarseDispRow F N s t Z i j‖ ≤ coarseDispTarget N/4 := by
  let Y := coarseDispPrimitive F N s t (Z i)
  let E := coarseFieldPrimitive F N s t (Z i)
  let m := ∫ y,Y y ∂μ
  let q := charge N
  let r := coarseDispTarget N
  let S := univ.erase i
  have hn : 0<N := by have := h.two; omega
  have hn1 : 0 < (N:ℝ) := by exact_mod_cast hn
  have hq0 : 0 ≤ q := by unfold q charge; positivity
  have hr : 0 ≤ r := by unfold r coarseDispTarget scRf gz powScale; positivity
  obtain ⟨_,_,_,_,_,_,hq,_,_,_,_,_,_⟩ := coarse_scale_bounds N h.two
  have hc : ((S.card:ℕ):ℝ) = (N:ℝ)-1 := by
    unfold S
    rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,Nat.cast_sub (by omega)]
    norm_num
  have hc0 : 0 ≤ (S.card:ℝ) := Nat.cast_nonneg _
  have hcn : (S.card:ℝ) ≤ N := by rw [hc]; linarith
  have hmean := coarseDisp_bias s t P Bs T pad Cf cf h hP hpad hsmall hscale ht μ D hD hDsmall hlo hhi (Z i)
  change ‖m-q • E‖ ≤ q*scTau N^2*coarseBiasSize N Bs D Cf cf at hmean
  have hE := coarseField_primitive_bound s t P Bs T pad Cf cf h hpad ht (Z i)
  have hcentEq : coarseCenteredRow F N s t μ Z i = ∑ k ∈ S, Y (Z k) - (S.card:ℝ) • m := by
    unfold coarseCenteredRow S
    rw [sum_sub_distrib,sum_const,←Nat.cast_smul_eq_nsmul ℝ]
  have hmeanErr : ‖(S.card:ℝ) • m-E‖ ≤ r/50 := by
    have heq : (S.card:ℝ) • m-E = (S.card:ℝ) • (m-q • E)-q • E := by
      have hq' : (N:ℝ)*q=1 := hq
      rw [smul_sub,←mul_smul,hc,show ((N:ℝ)-1)*q=1-q by nlinarith [hq'],sub_smul,one_smul]
      module
    rw [heq]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hc0,Real.norm_of_nonneg hq0]
    have hb0 : 0 ≤ q*scTau N^2*coarseBiasSize N Bs D Cf cf := (norm_nonneg _).trans hmean
    have hb' := (mul_le_mul hcn hmean (norm_nonneg _) hn1.le)
    have he' : (N:ℝ)*(q*scTau N^2*coarseBiasSize N Bs D Cf cf) = scTau N^2*coarseBiasSize N Bs D Cf cf := by
      rw [←mul_assoc,←mul_assoc,hq,one_mul]
    rw [he'] at hb'
    have hh := mul_le_mul_of_nonneg_left hE hq0
    change q*scTau N^2*Cf ≤ r/100 at hself
    nlinarith [hb',hbias,hh,hself]
  have hfull : ‖(∑ k ∈ S, Y (Z k))-E‖ ≤ r/6+r/50 := by
    have he : (∑ k ∈ S, Y (Z k))-E = coarseCenteredRow F N s t μ Z i+((S.card:ℝ) • m-E) := by rw [hcentEq]; abel
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add hcenter hmeanErr)
  have hcap : ‖Y (Z j)‖ ≤ r/100 := (coarseDisp_cap s t P Bs T pad Cf cf h hP hpad hsmall ht (Z i) (Z j)).trans hb
  change ‖(∑ k ∈ S.erase j, Y (Z k))-E‖ ≤ r/4
  by_cases hj : j ∈ S
  · have he : ∑ k ∈ S.erase j, Y (Z k) = (∑ k ∈ S, Y (Z k))-Y (Z j) := by
      rw [←sum_erase_add _ _ hj]; abel
    rw [he]
    have he' : (∑ k ∈ S, Y (Z k))-Y (Z j)-E = ((∑ k ∈ S, Y (Z k))-E)-Y (Z j) := by abel
    rw [he']
    exact (norm_sub_le _ _).trans ((add_le_add hfull hcap).trans (by linarith))
  · rw [erase_eq_of_notMem hj]
    exact hfull.trans (by linarith)

theorem coarseDispRow_delta {F : Pred} {N : ℕ} (s t u : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hP : P.Ok) (hpad : scTau N ≤ pad/2)
    (ht : t ∈ F.hor N) (hu : u ∈ F.hor N) (Z : Config N) (i j : Fin N) :
    coarseDispRow F N s t Z i j-coarseDispRow F N s u Z i j =
       scTau N • ∫ a in u..t, (charge N • ∑ k ∈ (univ.erase i).erase j, (1-F.Psi N (F.rel s Z i k a).1 (F.rel s Z i k F.α).2) • F.KR (F.rel s Z i k a).1 -
         ChaosF.E F.E.f a (F.path s Z i a).1) := by
  let S := (univ.erase i).erase j
  let g := fun k a => coarseDispForce F N s (Z i) (Z k) a
  let E := fun a => ChaosF.E F.E.f a (F.path s Z i a).1
  have hi (k : Fin N) : IntervalIntegrable (g k) volume u t :=
    coarseDisp_intervalIntegrable s P Bs T pad Cf cf h hP hpad (Z i) (Z k) u hu t ht
  have hE : IntervalIntegrable E volume u t := ((coarseField_continuousOn s P Bs T pad Cf cf h hpad (Z i)).mono (uIcc_subset_Icc hu ht)).intervalIntegrable
  have hs : IntervalIntegrable (fun a => ∑ k ∈ S, g k a) volume u t := by
    have he : (∑ k ∈ S, g k) = fun a => ∑ k ∈ S, g k a := by funext a; simp
    have hh := IntervalIntegrable.sum S fun k _ => hi k
    rw [he] at hh
    exact hh
  unfold coarseDispRow
  change (∑ k ∈ S, coarseDispPrimitive F N s t (Z i) (Z k))-coarseFieldPrimitive F N s t (Z i)-
     ((∑ k ∈ S, coarseDispPrimitive F N s u (Z i) (Z k))-coarseFieldPrimitive F N s u (Z i)) = _
  rw [show (∑ k ∈ S, coarseDispPrimitive F N s t (Z i) (Z k))-coarseFieldPrimitive F N s t (Z i)-
     ((∑ k ∈ S, coarseDispPrimitive F N s u (Z i) (Z k))-coarseFieldPrimitive F N s u (Z i)) =
     (∑ k ∈ S, (coarseDispPrimitive F N s t (Z i) (Z k)-coarseDispPrimitive F N s u (Z i) (Z k))) -
     (coarseFieldPrimitive F N s t (Z i)-coarseFieldPrimitive F N s u (Z i)) by rw [sum_sub_distrib]; abel]
  simp_rw [coarseDisp_primitive_delta s t u P Bs T pad Cf cf h hP hpad ht hu]
  rw [coarseField_primitive_delta s t u P Bs T pad Cf cf h hpad ht hu,←smul_sum]
  change (charge N*scTau N) • (∑ k ∈ S, ∫ a in u..t, g k a) - scTau N • (∫ a in u..t,E a) =
    scTau N • ∫ a in u..t, (charge N • (∑ k ∈ S, g k a)-E a)
  have hs' : IntervalIntegrable (fun a => charge N • ∑ k ∈ S, g k a) volume u t := by
    have he : charge N • (fun a => ∑ k ∈ S, g k a) = fun a => charge N • ∑ k ∈ S, g k a := by funext a; rfl
    have hh := hs.smul (charge N)
    rw [he] at hh
    exact hh
  rw [←intervalIntegral.integral_finsetSum (fun k _ => hi k), intervalIntegral.integral_sub hs' hE,
    intervalIntegral.integral_smul,smul_sub,smul_smul,mul_comm (scTau N) (charge N)]
end ChaosF.Proofs
