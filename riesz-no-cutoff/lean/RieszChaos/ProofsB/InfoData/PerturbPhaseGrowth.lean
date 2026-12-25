module
public import RieszChaos.ProofsB.InfoData.PerturbLocal
public import Mathlib.Analysis.Distribution.TemperateGrowth

@[expose] public section
namespace RieszChaos.ProofsB
open scoped ContDiff
open Finset

/-- Bracket derivatives of all orders have polynomial growth,
since the phase bracket is the Euclidean Bessel potential
composed with the continuous linear L²-product identification. -/
theorem w1_jb_temperate : japaneseBracket.HasTemperateGrowth := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ Pos Pos).symm
  have h := (Function.hasTemperateGrowth_one_add_norm_sq_rpow WNormE (1/2:ℝ)).comp e.hasTemperateGrowth
  convert h using 1
  funext z
  unfold japaneseBracket
  rw [Real.sqrt_eq_rpow,Function.comp_apply,←phaseNormSq_ofLp (e z)]
  rfl

theorem w1_perturb_base_temperate (L : ℝ) :
    (fun z : Phase=>-japaneseBracket z+Real.sin (L*(velocity z) 0)).HasTemperateGrowth := by
  let Q : Phase→L[ℝ] ℝ :=
    L • (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 3)).comp (ContinuousLinearMap.snd ℝ Pos Pos)
  have hsin := Real.hasTemperateGrowth_sin.comp Q.hasTemperateGrowth
  exact w1_jb_temperate.neg.add hsin

/-- The actual potential before taking its exponential. -/
noncomputable def w1PerturbPotential {ell : ℕ} (L : ℝ) (B : Phase→ℝ)
    (h : Fin ell→Phase→ℝ) (η : ParameterSpace ell) (z : Phase) : ℝ :=
  -japaneseBracket z+Real.sin (L*(velocity z) 0)+B z+∑ i,η i*h i z

theorem w1_perturb_potential_smooth {M m ell : ℕ} {a : ℝ} {C : ℕ→ℝ}
    {B : Phase→ℝ} {h : Fin ell→Phase→ℝ} (H : W1PerturbInput M m ell a C B h)
    (η : ParameterSpace ell) (L : ℝ) :
    ContDiff ℝ ((M+10:ℕ):ℕ∞) (w1PerturbPotential L B h η) := by
  have hs : ContDiff ℝ ((M+10:ℕ):ℕ∞) (fun z : Phase=>∑ i,η i*h i z) :=
    ContDiff.sum (fun i _=>contDiff_const.mul (H.bump_reg i))
  exact (((w1_perturb_base_temperate L).1.of_le (by simp)).add H.background_reg).add hs

/-- Uniform polynomial bounds of all finite-order phase jets of the
exact log potential. The dyadic amplitude and disjoint-support
input removes all m and dimension dependence at every r≤M+10. -/
theorem w1_perturb_potential_jet_growth (M : ℕ) (C : ℕ→ℝ) (L : ℝ) :
    ∃ p : ℕ,∃ D : ℝ,1≤D ∧
    ∀ (m ell : ℕ) (a : ℝ) (B : Phase→ℝ) (h : Fin ell→Phase→ℝ),
    W1PerturbInput M m ell a C B h→∀ η∈doubledParameterBox a ell,
      ∀ r≤M+10,∀ z,‖iteratedFDeriv ℝ r (w1PerturbPotential L B h η) z‖≤
        D*(1+‖z‖)^p := by
  obtain ⟨p,D₀,hD₀,hbase⟩ := (w1_perturb_base_temperate L).norm_iteratedFDeriv_le_uniform (M+10)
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
        (w1_perturb_amplitude H r hr)
  have hf : ContDiffAt ℝ r (fun z : Phase=>-japaneseBracket z+Real.sin (L*(velocity z) 0)) z :=
    ((w1_perturb_base_temperate L).1.of_le (by simp)).contDiffAt
  unfold w1PerturbPotential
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

end RieszChaos.ProofsB
