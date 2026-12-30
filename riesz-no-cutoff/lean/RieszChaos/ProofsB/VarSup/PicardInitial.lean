module

public import RieszChaos.ProofsB.VarSup.PicardJet
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Polynomial decay of all available initial derivatives

Adapted from the InfoData estimates for PerturbScoreAlgebra, PerturbPhaseGrowth, PerturbPhaseDecay, PerturbWeightedTransport, PerturbPhaseHolderWeight.
-/

@[expose] public section
namespace RieszChaos.ProofsB.VarSupPicard

section
open scoped RealInnerProductSpace

theorem velocity_score_dual {f : ℝ→Phase→ℝ} {t : ℝ} {z : Phase}
    {D : Phase→L[ℝ] ℝ} (hpos : 0<f t z)
    (hD : HasFDerivAt (fun w=>Real.log (f t w)) D z) :
    innerSL ℝ (velocityScore f t z) = D.comp (ContinuousLinearMap.inr ℝ Pos Pos) := by
  unfold velocityScore
  rw [ite_eq_right hpos.ne']
  have hd := hD.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)
  ext v
  rw [ContinuousLinearMap.comp_apply,innerSL_apply_apply,inner_gradient_left]
  exact congrArg (fun A : Pos→L[ℝ] ℝ=>A v) hd.fderiv

end

section
open scoped ContDiff
open Finset

abbrev WNormE := WithLp 2 (Pos × Pos)

lemma phaseNormSq_ofLp (w : WNormE) : phaseNormSq (WithLp.ofLp w) = ‖w‖ ^ 2 := by
  rw [phaseNormSq_def, WithLp.prod_norm_sq_eq_of_L2]
  rfl

theorem jb_temperate : japaneseBracket.HasTemperateGrowth := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ Pos Pos).symm
  have h := (Function.hasTemperateGrowth_one_add_norm_sq_rpow WNormE (1/2:ℝ)).comp e.hasTemperateGrowth
  convert h using 1
  funext z
  unfold japaneseBracket
  rw [Real.sqrt_eq_rpow,Function.comp_apply,←phaseNormSq_ofLp (e z)]
  rfl

theorem perturb_base_temperate (L : ℝ) :
    (fun z : Phase=>-japaneseBracket z+Real.sin (L*(velocity z) 0)).HasTemperateGrowth := by
  let Q : Phase→L[ℝ] ℝ :=
    L • (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 3)).comp (ContinuousLinearMap.snd ℝ Pos Pos)
  have hsin := Real.hasTemperateGrowth_sin.comp Q.hasTemperateGrowth
  exact jb_temperate.neg.add hsin

noncomputable def PerturbPotential {ell : ℕ} (L : ℝ) (B : Phase→ℝ)
    (h : Fin ell→Phase→ℝ) (η : ParameterSpace ell) (z : Phase) : ℝ :=
  -japaneseBracket z+Real.sin (L*(velocity z) 0)+B z+∑ i,η i*h i z

theorem perturb_potential_smooth {M m ell : ℕ} {a : ℝ} {C : ℕ→ℝ}
    {B : Phase→ℝ} {h : Fin ell→Phase→ℝ} (H : PerturbInput M m ell a C B h)
    (η : ParameterSpace ell) (L : ℝ) :
    ContDiff ℝ ((M+10:ℕ):ℕ∞) (PerturbPotential L B h η) := by
  have hs : ContDiff ℝ ((M+10:ℕ):ℕ∞) (fun z : Phase=>∑ i,η i*h i z) :=
    ContDiff.sum (fun i _=>contDiff_const.mul (H.bump_reg i))
  exact (((perturb_base_temperate L).1.of_le (by simp)).add H.background_reg).add hs

theorem perturb_potential_jet_growth (M : ℕ) (C : ℕ→ℝ) (L : ℝ) :
    ∃ p : ℕ,∃ D : ℝ,1≤D ∧
    ∀ (m ell : ℕ) (a : ℝ) (B : Phase→ℝ) (h : Fin ell→Phase→ℝ),
    PerturbInput M m ell a C B h→∀ η∈doubledParameterBox a ell,
      ∀ r≤M+10,∀ z,‖iteratedFDeriv ℝ r (PerturbPotential L B h η) z‖≤
        D*(1+‖z‖)^p := by
  obtain ⟨p,D₀,hD₀,hbase⟩ := (perturb_base_temperate L).norm_iteratedFDeriv_le_uniform (M+10)
  let Csum := ∑ i∈range (M+11),|C i|
  let D := 1+D₀+3*Csum
  have hCs : 0≤Csum := sum_nonneg fun i _=>abs_nonneg _
  have hD : 1≤D := by unfold D; linarith
  refine ⟨p,D,hD,?_⟩
  intro m ell a B h H η hη r hr z
  have hCr : C r≤Csum := (le_abs_self _).trans
    (single_le_sum (f:=fun i=>|C i|) (fun i _=>abs_nonneg _) (mem_range.mpr (by omega)))
  have hB : ContDiffAt ℝ r B z := (H.background_reg.of_le (by exact_mod_cast hr)).contDiffAt
  have hh (i : Fin ell) : ContDiffAt ℝ r (h i) z :=
    ((H.bump_reg i).of_le (by exact_mod_cast hr)).contDiffAt
  have hS : ContDiffAt ℝ r (fun z : Phase=>∑ i,η i*h i z) z :=
    (ContDiff.sum (fun i _=>(contDiff_const.mul (H.bump_reg i)))) |>.of_le (by exact_mod_cast hr) |>.contDiffAt
  have hSbound : ‖iteratedFDeriv ℝ r (fun z : Phase=>∑ i,η i*h i z) z‖≤2*C r := by
    rw [iteratedFDeriv_fun_sum_apply (fun i _=>contDiffAt_const.mul (hh i))]
    calc
      _ ≤ ∑ i,‖iteratedFDeriv ℝ r (fun z=>η i*h i z) z‖ := norm_sum_le _ _
      _ = ∑ i,|η i| *‖iteratedFDeriv ℝ r (h i) z‖ := by
        apply sum_congr rfl
        intro i hi
        rw [show (fun z=>η i*h i z)=(fun z=>η i • h i z) by rfl,
          iteratedFDeriv_const_smul_apply' (hh i),norm_smul,Real.norm_eq_abs]
      _ ≤ ∑ i,2*a*‖iteratedFDeriv ℝ r (h i) z‖ := sum_le_sum fun i _=>
        mul_le_mul_of_nonneg_right (hη i) (norm_nonneg _)
      _ = 2*a*(∑ i,‖iteratedFDeriv ℝ r (h i) z‖) := (mul_sum _ _ _).symm
      _ ≤ 2*a*(C r*(m:ℝ)^(3+r)) :=
        mul_le_mul_of_nonneg_left (H.bumps_bound r hr z) (by linarith [H.a_pos])
      _ = 2*C r*(a*(m:ℝ)^(3+r)) := by ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (by norm_num) (H.const_nonneg r))
        (perturb_amplitude H r hr)
  have hf : ContDiffAt ℝ r (fun z : Phase=>-japaneseBracket z+Real.sin (L*(velocity z) 0)) z :=
    ((perturb_base_temperate L).1.of_le (by simp)).contDiffAt
  unfold PerturbPotential
  rw [fun_iteratedFDeriv_add_apply (hf.add hB) hS,fun_iteratedFDeriv_add_apply hf hB]
  have h₁ := norm_add_le (iteratedFDeriv ℝ r (fun z : Phase=>-japaneseBracket z+Real.sin (L*(velocity z) 0)) z)
    (iteratedFDeriv ℝ r B z)
  have h₂ := norm_add_le (iteratedFDeriv ℝ r (fun z : Phase=>-japaneseBracket z+Real.sin (L*(velocity z) 0)) z+
      iteratedFDeriv ℝ r B z) (iteratedFDeriv ℝ r (fun z : Phase=>∑ i,η i*h i z) z)
  have hp : 1≤(1+‖z‖)^p := one_le_pow₀ (by linarith [norm_nonneg z])
  have hval := hbase r hr z
  have hBB := H.background_bound r hr z
  have hCprod : 3*Csum≤3*Csum*(1+‖z‖)^p := by exact le_mul_of_one_le_right (by positivity) hp
  unfold D
  nlinarith only [h₁,h₂,hval,hBB,hSbound,hCr,hCprod,hp]

end

section
open MeasureTheory Set
open scoped ContDiff

theorem pow_mul_exp_neg_le_factorial (x : ℝ) (hx : 0≤x) (n : ℕ) :
    x^n*Real.exp (-x)≤(Nat.factorial n:ℝ) := by
  have H := Real.pow_div_factorial_le_exp x hx n
  have hf : 0<(Nat.factorial n:ℝ) := by positivity
  have he := (div_le_iff₀ hf).mp H
  rw [Real.exp_neg]
  exact (mul_inv_le_iff₀ (Real.exp_pos x)).mpr (by simpa [mul_comm] using he)

theorem norm_exp_jet (x : ℝ) (j : ℕ) :
    ‖iteratedFDeriv ℝ j Real.exp x‖=Real.exp x := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have he := congrFun (iteratedDeriv_exp_const_mul j 1) x
  simpa [Real.norm_eq_abs,abs_of_pos (Real.exp_pos x)] using congrArg norm he

theorem perturb_initial_rapid_decay (M : ℕ) (C : ℕ→ℝ) (L : ℝ) :
    ∀ j≤M+10,∀ k : ℕ,∃ R : ℝ,0≤R ∧
      ∀ (m ell : ℕ) (a : ℝ) (B : Phase→ℝ) (h : Fin ell→Phase→ℝ),
      PerturbInput M m ell a C B h→∀ η∈doubledParameterBox a ell,
      ∀ z,japaneseBracket z^k*‖iteratedFDeriv ℝ j (PerturbDatum L B h η) z‖≤R := by
  obtain ⟨p,D,hD,hgrowth⟩ := perturb_potential_jet_growth M C L
  let J := ∫ z : Phase, Real.exp (-japaneseBracket z)
  have hJ : 0<J := MeasureTheory.integral_exp_pos varSup_exp_integrable
  let K := 1+3*C 0
  let A := Real.exp K/(Real.exp (-K)*J)
  have hA : 0<A := by unfold A; positivity
  intro j hj k
  let R := (Nat.factorial j:ℝ)*A*D^j*2^(p*j)*(Nat.factorial (k+p*j):ℝ)
  refine ⟨R,by unfold R; positivity,?_⟩
  intro m ell a B h H η hη z
  let V := PerturbPotential L B h η
  let Z := ∫ z,PerturbWeight L B h η z
  obtain ⟨hi,hpos,_⟩ := perturb_initial_mass H η hη L
  have hZ : 0<Z := by
    have hp := hpos 0
    change 0<PerturbWeight L B h η 0/Z at hp
    exact (div_pos_iff.mp hp).resolve_right
      (fun h=>not_lt_of_gt (Real.exp_pos _) h.1) |>.2
  have hiw : Integrable (PerturbWeight L B h η) := by
    have he : PerturbWeight L B h η = fun z=>PerturbDatum L B h η z*Z := by
      funext z
      change _=PerturbWeight L B h η z/Z*Z
      field_simp
    rw [he]
    exact hi.mul_const _
  have hZlow : Real.exp (-K)*J≤Z := by
    unfold Z J
    rw [←integral_const_mul]
    exact integral_mono (varSup_exp_integrable.const_mul _) hiw
      (fun z=>(perturb_weight_bounds H η hη L z).1)
  have hW : Real.exp (V z)=PerturbWeight L B h η z := rfl
  have hnorm : Z⁻¹*Real.exp (V z)≤A*Real.exp (-japaneseBracket z) := by
    rw [hW]
    calc
      _ = PerturbWeight L B h η z/Z := by ring
      _ ≤ (Real.exp K*Real.exp (-japaneseBracket z))/Z :=
        div_le_div_of_nonneg_right (perturb_weight_bounds H η hη L z).2 hZ.le
      _ ≤ (Real.exp K*Real.exp (-japaneseBracket z))/(Real.exp (-K)*J) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hZlow
      _ = _ := by unfold A; ring
  have hV := perturb_potential_smooth H η L
  have hg := hgrowth m ell a B h H η hη
  let U := D*(1+‖z‖)^p
  have hU : 1≤U := one_le_mul_of_one_le_of_one_le hD
    (one_le_pow₀ (by linarith [norm_nonneg z]))
  have he := norm_iteratedFDeriv_comp_le (g:=Real.exp) (f:=V)
    (n:=j) (N:=((M+10:ℕ):ℕ∞)) Real.contDiff_exp hV (by exact_mod_cast hj)
    z (C:=Real.exp (V z)) (D:=U)
    (fun i _=>by rw [norm_exp_jet])
    (fun i hi hij=>(hg i (hij.trans hj) z).trans (by
      change U≤U^i
      exact (pow_one U).symm.le.trans (pow_le_pow_right₀ hU hi)))
  have hf0 : PerturbDatum L B h η=fun z=>Z⁻¹ • (Real.exp ∘ V) z := by
    funext z
    unfold PerturbDatum
    change PerturbWeight L B h η z/Z=Z⁻¹*Real.exp (V z)
    rw [show Real.exp (V z)=PerturbWeight L B h η z from rfl]
    ring
  have hcd : ContDiffAt ℝ j (Real.exp ∘ V) z :=
    (Real.contDiff_exp.comp (hV.of_le (by exact_mod_cast hj))).contDiffAt
  rw [hf0,iteratedFDeriv_const_smul_apply' hcd,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hZ)]
  have hJz := japaneseBracket_pos z
  have hb := RieszChaos.Proofs.pr_jb_ge z
  have hpoly : (1+‖z‖)^(p*j)≤(2*japaneseBracket z)^(p*j) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  calc
    _ ≤ japaneseBracket z^k*(Z⁻¹*(Nat.factorial j*Real.exp (V z)*U^j)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity)
    _ = Nat.factorial j*(Z⁻¹*Real.exp (V z))*D^j*(1+‖z‖)^(p*j)*japaneseBracket z^k := by
      unfold U
      rw [mul_pow,pow_mul]
      ring
    _ ≤ Nat.factorial j*(A*Real.exp (-japaneseBracket z))*D^j*
        (2*japaneseBracket z)^(p*j)*japaneseBracket z^k := by gcongr
    _ = Nat.factorial j*A*D^j*2^(p*j)*(japaneseBracket z^(k+p*j)*Real.exp (-japaneseBracket z)) := by
      rw [mul_pow,pow_add]; ring
    _ ≤ R := by
      unfold R
      exact mul_le_mul_of_nonneg_left (pow_mul_exp_neg_le_factorial _ hJz.le _) (by positivity)

end

section
open Set Finset
open scoped ContDiff

theorem jb_norm_comparison (z : Phase) :
    max 1 ‖z‖ ≤ japaneseBracket z ∧ japaneseBracket z ≤ 1+2*‖z‖ := by
  have hc := jb_component_le z
  have h0 : 1 ≤ japaneseBracket z := by
    unfold japaneseBracket
    apply (Real.le_sqrt (by norm_num) (by linarith [phaseNormSq_nonneg z])).2
    linarith [phaseNormSq_nonneg z]
  refine ⟨max_le h0 (by rw [Prod.norm_def]; exact max_le hc.1 hc.2),?_⟩
  have h1 : ‖z.1‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have h2 : ‖z.2‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  unfold japaneseBracket phaseNormSq
  apply (Real.sqrt_le_iff).2
  refine ⟨by positivity,?_⟩
  nlinarith [norm_nonneg z,sq_nonneg ‖z‖,mul_nonneg (sub_nonneg.mpr h1) (add_nonneg (norm_nonneg z) (norm_nonneg z.1)),
    mul_nonneg (sub_nonneg.mpr h2) (add_nonneg (norm_nonneg z) (norm_nonneg z.2))]

end

section
open Set Finset
open scoped ContDiff

noncomputable def PhaseWeight (z : Phase) : ℝ := (japaneseBracket z^10)⁻¹

theorem phase_weight_slow : SlowW PhaseWeight := by
  refine ⟨fun z=>inv_nonneg.mpr (pow_nonneg (japaneseBracket_pos z).le _),3^10,?_⟩
  intro z z' hz
  have hd : ‖japaneseBracket z-japaneseBracket z'‖≤2*‖z-z'‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun x _=>jb_smooth.differentiable (by simp) x)
      (fun x _=>jb_fderiv_bound x) (mem_univ _) (mem_univ _)
  rw [Real.norm_eq_abs] at hd
  have h1 : 1 ≤ japaneseBracket z' := (le_max_left _ _).trans (jb_norm_comparison z').1
  have h : japaneseBracket z≤3*japaneseBracket z' := by linarith [le_abs_self (japaneseBracket z-japaneseBracket z')]
  have hPow := pow_le_pow_left₀ (japaneseBracket_pos z).le h 10
  unfold PhaseWeight
  rw [←div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀
    (pow_pos (japaneseBracket_pos z') _) (pow_pos (japaneseBracket_pos z) _),one_mul]
  simpa only [mul_pow] using hPow

end

end RieszChaos.ProofsB.VarSupPicard
