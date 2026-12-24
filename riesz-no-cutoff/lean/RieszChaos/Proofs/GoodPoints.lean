module

public import RieszChaos.Information.PosteriorDefs
public import RieszChaos.Proofs.ParameterCentring
public import RieszChaos.Proofs.HoeffdingArray
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

namespace RieszChaos.Proofs
open MeasureTheory Filter Set
open scoped ENNReal Matrix.Norms.L2Operator Topology

theorem doubled_box_eq_cube {ell : ℕ} (a : ℝ) :
    doubledParameterBox a ell = cube (0 : Euc ell) (2*a) := by
  ext x; simp [doubledParameterBox,cube]

theorem density_slice_measurable {ell : ℕ} (g : ParameterSpace ell → Phase → ℝ) (a : ℝ)
    (hm : JointMeasurableOnDoubledBox g a) (x : ParameterSpace ell)
    (hx : x∈doubledParameterBox a ell) : Measurable (g x) :=
  hm.comp (measurable_const (a := (⟨x,hx⟩ : doubledParameterBox a ell)) |>.prodMk measurable_id)

theorem score_bound_on_box {ell : ℕ} (g : ParameterSpace ell → Phase → ℝ)
    (a Cstar : ℝ) (m : ℕ) (ha : 0<a)
    (hd : paramLogDerivativeBound g a m Cstar)
    (x : ParameterSpace ell) (hx : x∈doubledParameterBox a ell) (i : Fin ell) (z : Phase) :
    |fisherScore g a x z i| ≤ Cstar*(m:ℝ)^9 := by
  have hu : UniqueDiffOn ℝ (doubledParameterBox a ell) := by
    rw [doubled_box_eq_cube]; exact cube_uniqueDiff 0 _ (by positivity)
  have h := hd.2 1 (by norm_num) (by norm_num) (fun _ => i) x hx z
  norm_num at h
  simpa only [paramPartialDeriv,iteratedFDerivWithin_one_apply (hu x hx),fisherScore] using h

theorem hess_bound_on_box {ell : ℕ} (g : ParameterSpace ell → Phase → ℝ)
    (a Cstar : ℝ) (m : ℕ)
    (hd : paramLogDerivativeBound g a m Cstar)
    (x : ParameterSpace ell) (hx : x∈doubledParameterBox a ell) (i j : Fin ell) (z : Phase) :
    |hessCoord (doubledParameterBox a ell) (fun y => Real.log (g y z)) x i j| ≤ Cstar*(m:ℝ)^18 := by
  have h := hd.2 2 (by norm_num) (by norm_num) (fun r => if r=0 then i else j) x hx z
  norm_num at h
  exact h

theorem score_hessian_means {ell : ℕ} (g : ParameterSpace ell → Phase → ℝ)
    (a Cstar : ℝ) (m : ℕ) (ha : 0<a) (hCs : 0<Cstar)
    (hp : ∀ x ∈ doubledParameterBox a ell, IsPositiveProbabilityDensity (g x))
    (hm : JointMeasurableOnDoubledBox g a) (hd : paramLogDerivativeBound g a m Cstar)
    (x : ParameterSpace ell) (hx : x∈doubledParameterBox a ell) :
    (∀ i, Measurable (fun z => fisherScore g a x z i) ∧
      (∫ z, fisherScore g a x z i ∂(oneParticleMeasure (g x)))=0) ∧
    (∀ i j, Measurable (fun z => hessCoord (doubledParameterBox a ell) (fun y => Real.log (g y z)) x i j) ∧
      (∫ z, hessCoord (doubledParameterBox a ell) (fun y => Real.log (g y z)) x i j
        ∂(oneParticleMeasure (g x)))= -fisherMatrix g a x i j) := by
  let s := cube (0 : Euc ell) (2*a)
  have he : doubledParameterBox a ell = s := doubled_box_eq_cube a
  have hxs : x∈s := he ▸ hx
  have hh (y : Euc ell) (hy : y∈s) : y∈doubledParameterBox a ell := he.symm ▸ hy
  have hL (z : Phase) : ContDiffOn ℝ 3 (fun y => Real.log (g y z)) s := he ▸ hd.1 z
  have hS (y : Euc ell) (hy : y∈s) (i : Fin ell) (z : Phase) :
      |scoreCoord s (fun y => Real.log (g y z)) y i| ≤ Cstar*(m:ℝ)^9 := by
    rw [←he]; exact score_bound_on_box g a Cstar m ha hd y (hh y hy) i z
  have hH (y : Euc ell) (hy : y∈s) (i j : Fin ell) (z : Phase) :
      |hessCoord s (fun y => Real.log (g y z)) y i j| ≤ Cstar*(m:ℝ)^18 := by
    rw [←he]; exact hess_bound_on_box g a Cstar m hd y (hh y hy) i j z
  have hgm : Measurable (g x) := density_slice_measurable g a hm x hx
  have hmeasure (F : Phase → ℝ) :
      (∫ z, F z ∂(oneParticleMeasure (g x))) = ∫ z, F z*g x z := by
    rw [oneParticleMeasure]
    have h := integral_withDensity_eq_integral_toReal_smul (μ := (volume : Measure Phase))
      (f := fun z => ENNReal.ofReal (g x z)) (ENNReal.measurable_ofReal.comp hgm)
      (ae_of_all _ (fun z => ENNReal.ofReal_lt_top)) F
    rw [h]
    apply integral_congr_ae
    exact ae_of_all _ (fun z => by change (ENNReal.ofReal (g x z)).toReal • F z = F z*g x z; rw [ENNReal.toReal_ofReal ((hp x hx).positive z).le]; simp [mul_comm])
  constructor
  · intro i
    obtain ⟨hM,hc⟩ := score_integral_centring volume (2*a) (by positivity) g (Cstar*(m:ℝ)^9)
      (by positivity) (fun y hy => (hp y (hh y hy)).positive)
      (fun y hy => density_slice_measurable g a hm y (hh y hy))
      (fun y hy => (hp y (hh y hy)).integrable)
      (fun y hy => (hp y (hh y hy)).integral_eq_one) hL hS x hxs i
    rw [←doubled_box_eq_cube a] at hM hc
    refine ⟨hM,?_⟩
    rw [hmeasure]
    exact hc
  · intro i j
    obtain ⟨hM,hc⟩ := hessian_integral_centring volume (2*a) (by positivity) g (Cstar*(m:ℝ)^9)
      (Cstar*(m:ℝ)^18) (by positivity) (by positivity) (fun y hy => (hp y (hh y hy)).positive)
      (fun y hy => density_slice_measurable g a hm y (hh y hy))
      (fun y hy => (hp y (hh y hy)).integrable)
      (fun y hy => (hp y (hh y hy)).integral_eq_one) hL hS hH x hxs i j
    rw [←doubled_box_eq_cube a] at hM hc
    refine ⟨hM,?_⟩
    rw [hmeasure]
    exact hc

theorem score_log_product {ell k : ℕ} (g : ParameterSpace ell → Phase → ℝ)
    (a : ℝ) (ha : 0<a) (hp : ∀ x ∈ doubledParameterBox a ell, IsPositiveProbabilityDensity (g x))
    (hd : ∀ z, ContDiffOn ℝ 3 (fun x => Real.log (g x z)) (doubledParameterBox a ell))
    (x : ParameterSpace ell) (hx : x∈doubledParameterBox a ell) (Z : Config k) :
    (∀ i : Fin ell, fderivWithin ℝ (fun y => Real.log (productDensity (g y) Z))
      (doubledParameterBox a ell) x (EuclideanSpace.single i 1) =
      ∑ r : Fin k, fisherScore g a x (Z r) i) ∧
    (∀ i j, likelihoodHessianWithin (doubledParameterBox a ell)
      (fun y => Real.log (productDensity (g y) Z)) x i j =
      ∑ r : Fin k, hessCoord (doubledParameterBox a ell) (fun y => Real.log (g y (Z r))) x i j) := by
  have hu : UniqueDiffOn ℝ (doubledParameterBox a ell) := by
    rw [doubled_box_eq_cube]; exact cube_uniqueDiff 0 _ (by positivity)
  have he : EqOn (fun y => Real.log (productDensity (g y) Z))
      (fun y => ∑ r : Fin k, Real.log (g y (Z r))) (doubledParameterBox a ell) := by
    intro y hy
    exact Real.log_prod (fun r _ => (hp y hy).positive (Z r) |>.ne')
  constructor
  · intro i
    rw [fderivWithin_congr' he hx, fderivWithin_fun_sum (hu x hx)
      (fun r _ => (hd (Z r)).differentiableOn (by norm_num) x hx)]
    simp [fisherScore]
  · intro i j
    unfold likelihoodHessianWithin
    rw [iteratedFDerivWithin_congr he hx 2,iteratedFDerivWithin_fun_sum_apply hu hx
      (fun r _ => ((hd (Z r)).contDiffWithinAt hx).of_le (by norm_num))]
    simp [hessCoord]


theorem measurable_clm_of_coordinates {Ω : Type*} [MeasurableSpace Ω] {ell : ℕ}
    (G : Ω → Euc ell →L[ℝ] ℝ)
    (hG : ∀ i : Fin ell, Measurable (fun w => G w (EuclideanSpace.single i 1))) :
    Measurable G := by
  have he : G = fun w => ∑ i : Fin ell, (G w (EuclideanSpace.single i 1)) • EuclideanSpace.proj i := by
    funext w
    ext x
    have hu : (∑ i : Fin ell, x i • (EuclideanSpace.single i 1 : Euc ell)) = x := by
      simpa only [EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr] using
        (EuclideanSpace.basisFun (Fin ell) ℝ).sum_repr x
    conv_lhs => rw [←hu,map_sum]
    simp [smul_eq_mul,mul_comm]
  rw [he]
  exact Finset.measurable_sum _ (fun i _ => (hG i).smul measurable_const)

theorem measurable_matrix_of_coordinates {Ω : Type*} [MeasurableSpace Ω] {ell : ℕ}
    (H : Ω → Matrix (Fin ell) (Fin ell) ℝ)
    (hH : ∀ i j, Measurable (fun w => H w i j)) : Measurable H := by
  exact measurable_pi_iff.mpr (fun i => measurable_pi_iff.mpr (hH i))

theorem product_goodpoint {ell : ℕ} (g : ParameterSpace ell → Phase → ℝ)
    (a C Cstar : ℝ) (m N k : ℕ) (ha : 0<a) (hC : 0<C) (hCs : 0<Cstar)
    (hN : 0<N) (hk : 0<k) (hkN : k≤N) (hm2 : 2≤m)
    (hell : (ell:ℝ)≤C*(m:ℝ)^6)
    (hp : ∀ x ∈ doubledParameterBox a ell, IsPositiveProbabilityDensity (g x))
    (hm : JointMeasurableOnDoubledBox g a) (hd : paramLogDerivativeBound g a m Cstar)
    (x : ParameterSpace ell) (hx : x∈doubledParameterBox a ell)
    (B : Matrix (Fin ell) (Fin ell) ℝ)
    (hB : (N:ℝ) • B = (k:ℝ) • fisherMatrix g a x) :
    let bad := {Z : Config k | ¬ IsGoodPointOn (doubledParameterBox a ell)
          (fun y => Real.log (productDensity (g y) Z)) B N x}
    MeasurableSet bad ∧
      productMeasure (oneParticleMeasure (g x)) k bad ≤
        ENNReal.ofReal (4*(ell:ℝ)^2*Real.exp (-(1/(8*C^2*Cstar^2))*(N:ℝ)^((1:ℝ)/50)/(m:ℝ)^48)) := by
  intro bad
  let μ := oneParticleMeasure (g x)
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_oneParticleMeasure_of_density (hp x hx)
  let G := fun Z : Config k => fderivWithin ℝ (fun y => Real.log (productDensity (g y) Z))
    (doubledParameterBox a ell) x
  let H := fun Z : Config k => likelihoodHessianWithin (doubledParameterBox a ell)
    (fun y => Real.log (productDensity (g y) Z)) x +(N:ℝ) • B
  let score := fun i z => fisherScore g a x z i
  let hess := fun i j z => hessCoord (doubledParameterBox a ell) (fun y => Real.log (g y z)) x i j
  obtain ⟨hs,hh⟩ := score_hessian_means g a Cstar m ha hCs hp hm hd x hx
  have hG (Z : Config k) (i : Fin ell) : G Z (EuclideanSpace.single i 1) =
      ∑ r : Fin k, (score i (Z r)-∫ z, score i z ∂μ) := by
    rw [(score_log_product g a ha hp hd.1 x hx Z).1 i]
    simp [score,μ,(hs i).2]
  have hH (Z : Config k) (i j : Fin ell) : H Z i j =
      ∑ r : Fin k, (hess i j (Z r)-∫ z,hess i j z ∂μ) := by
    change likelihoodHessianWithin (doubledParameterBox a ell) (fun y => Real.log (productDensity (g y) Z)) x i j +
      ((N:ℝ) • B) i j = _
    rw [hB,Matrix.smul_apply,(score_log_product g a ha hp hd.1 x hx Z).2 i j]
    simp [hess,μ,(hh i j).2,Finset.sum_add_distrib,smul_eq_mul]
  have hGm : Measurable G := measurable_clm_of_coordinates G fun i => by
    simp_rw [hG]
    exact Finset.measurable_sum _ (fun r _ => ((hs i).1.comp (measurable_pi_apply r)).sub_const _)
  have hHm : Measurable H := measurable_matrix_of_coordinates H fun i j => by
    simp_rw [hH]
    exact Finset.measurable_sum _ (fun r _ => ((hh i j).1.comp (measurable_pi_apply r)).sub_const _)
  have hbad : bad = {Z | (N:ℝ)^((51:ℝ)/100) < ‖G Z‖+‖H Z‖} := by ext Z; simp [bad,IsGoodPointOn,G,H,not_le]
  rw [hbad]
  refine ⟨measurableSet_lt measurable_const (hGm.norm.add hHm.norm),?_⟩
  apply hoeffding_array μ C Cstar hC hCs N k m ell hN hk hkN hm2 hell score hess
    (fun i => (hs i).1) (fun i j => (hh i j).1) ?_ ?_ G H hG hH
  · intro i z
    apply (score_bound_on_box g a Cstar m ha hd x hx i z).trans
    gcongr
    all_goals first | exact_mod_cast (show 1≤m by omega) | decide
  · exact fun i j z => hess_bound_on_box g a Cstar m hd x hx i j z

theorem scale_N_a {N m : ℕ} (a : ℝ) (hm : 2≤m)
    (hmN : (m:ℝ)≤(N:ℝ)^((1:ℝ)/10000)) (ha : (N:ℝ)^(-(1:ℝ)/100)≤a) :
    0<N ∧ 0<a := by
  have hN : 0<N := by
    by_contra! hn
    have : N=0 := by omega
    subst N; norm_num at hmN; omega
  exact ⟨hN,(Real.rpow_pos_of_pos (by exact_mod_cast hN) _).trans_le ha⟩

theorem hoeffding_goodPoint_P1_proof :
    ∀ (c C Cstar : ℝ), 0 < c → 0 < C → 0 < Cstar →
      ∃ (C_h c_h : ℝ), 0 < C_h ∧ 0 < c_h ∧
        ∀ (N m ell k : ℕ) (a t : ℝ) (D : ParameterizedLaw ell)
          (η : ParameterSpace ell),
          2 ≤ m →
          (m : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10000) →
          (ell : ℝ) ≤ C * (m : ℝ) ^ 6 →
          (N : ℝ) ^ (-(1 : ℝ) / 100) ≤ a →
          0 < t →
          k ≤ N →
          (1 / 2 : ℝ) ≤ posteriorP N k →
          η ∈ doubledParameterBox a ell →
          FisherSpectralBounds D a N t c C →
          PosteriorDensityAssumptions D a N t →
          PosteriorDerivativeBounds D a N t m Cstar →
          posteriorQ D N k t η
              {Y : Config k | ¬ goodPointP1 D a N k t Y η} ≤
            ENNReal.ofReal
              (C_h * (ell : ℝ) ^ 2 *
                Real.exp (-c_h * (N : ℝ) ^ ((1 : ℝ) / 50) /
                  (m : ℝ) ^ 48)) := by
  intro c C Cstar hc hC hCs
  refine ⟨4,1/(8*C^2*Cstar^2),by norm_num,by positivity,?_⟩
  intro N m ell k a t D η hm hmN hell ha ht hkN hfrac hη hspec hD hder
  obtain ⟨hN,ha'⟩ := scale_N_a a hm hmN ha
  have hk : 0<k := by
    by_contra! h
    have hk0 : k=0 := by omega
    subst k
    norm_num [posteriorP] at hfrac
  have hB : (N:ℝ) • (posteriorP N k • fisherTime D a N t η) = (k:ℝ) • fisherMatrix (D.qt N t) a η := by
    rw [smul_smul]
    congr 1
    unfold posteriorP
    field_simp
  exact (product_goodpoint (D.qt N t) a C Cstar m N k ha' hC hCs hN hk hkN hm hell
    hD.2.1 hD.2.2.2.1 hder.2 η hη _ hB).2

theorem hoeffding_goodPoint_P0_proof :
    ∀ (c C Cstar : ℝ), 0 < c → 0 < C → 0 < Cstar →
      ∃ (C_h c_h : ℝ), 0 < C_h ∧ 0 < c_h ∧
        ∀ (N m ell : ℕ) (a t : ℝ) (D : ParameterizedLaw ell)
          (S : ℝ → Config N → Config N) (η : ParameterSpace ell),
          2 ≤ m →
          (m : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10000) →
          (ell : ℝ) ≤ C * (m : ℝ) ^ 6 →
          (N : ℝ) ^ (-(1 : ℝ) / 100) ≤ a →
          0 < t →
          η ∈ doubledParameterBox a ell →
          FisherSpectralBounds D a N t c C →
          PosteriorDensityAssumptions D a N t →
          PosteriorDerivativeBounds D a N t m Cstar →
          IsRieszParticleFlow 2 S →
          particleLaw S (D.f0 η) t
              {X : Config N | ¬ goodPointP0 S D a t X η} ≤
            ENNReal.ofReal
              (C_h * (ell : ℝ) ^ 2 *
                Real.exp (-c_h * (N : ℝ) ^ ((1 : ℝ) / 50) /
                  (m : ℝ) ^ 48)) := by
  intro c C Cstar hc hC hCs
  refine ⟨4,1/(8*C^2*Cstar^2),by norm_num,by positivity,?_⟩
  intro N m ell a t D S η hm hmN hell ha ht hη hspec hD hder hS
  obtain ⟨hN,ha'⟩ := scale_N_a a hm hmN ha
  let bad := {Z : Config N | ¬ IsGoodPointOn (doubledParameterBox a ell)
    (fun y => Real.log (productDensity (D.f0 y) Z)) (fisherInitial D a η) N η}
  have H := product_goodpoint D.f0 a C Cstar m N N ha' hC hCs hN hN le_rfl hm hell
    hD.1 hD.2.2.1 hder.1 η hη (fisherInitial D a η) rfl
  have hbad : {X : Config N | ¬ goodPointP0 S D a t X η} = (S (-t)) ⁻¹' bad := by
    ext X; rfl
  rw [hbad,particleLaw,pushforwardLaw,Measure.map_apply (hS.measurable t) (H.1.preimage (hS.measurable (-t)))]
  have hμ : initialProductLaw (D.f0 η) N ≪ (volume : Measure (Config N)) := by
    rw [initialProductLaw,productMeasure_eq_withDensity (density_slice_measurable D.f0 a hD.2.2.1 η hη)]
    exact withDensity_absolutelyContinuous _ _
  have hfree : ∀ᵐ Z ∂(initialProductLaw (D.f0 η) N), IsCollisionFree Z := by
    have hfreeV : ∀ᵐ Z ∂(volume : Measure (Config N)), IsCollisionFree Z := by
      rw [ae_iff]; simpa [isCollisionFree_iff_not_mem_collisionSet] using volume_collisionSet_eq_zero N
    exact hμ.ae_le hfreeV
  have he : (S t) ⁻¹' ((S (-t)) ⁻¹' bad) =ᵐ[initialProductLaw (D.f0 η) N] bad := by
    filter_upwards [hfree] with Z hZ
    simp [hS.flow_neg_apply t hZ]
  rw [measure_congr he]
  exact H.2

end RieszChaos.Proofs
