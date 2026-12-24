module
public import ChaosF.Level1.Proofs.NearCover
public import ChaosF.Section5.Proofs.CoefScales

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
open scoped ENNReal

/-- Choose the number of separated receivers and the Bernstein
parameter at the exact likelihood scale. -/
theorem light_near_confidence (a : ℝ) (ha : 0 < a) (N : ℕ) (hN : 2 ≤ N) :
    ∃ n : ℕ,1 ≤ n ∧ (n:ℝ) ≤ 2*likelihoodScale N ∧
      ∃ lam : ℝ,1 ≤ lam ∧ lam=(a+10)*logScale N ∧
        6*(6*(N:ℝ))^n*Real.exp (-(n*lam)) ≤ Real.exp (-a*likelihoodScale N) := by
  let p := likelihoodScale N
  let L := logScale N
  let n := ⌈p⌉₊
  let lam := (a+10)*L
  have hp : 1 ≤ p := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [eta])
  have hL : 1 ≤ L := mid_logScale_one_le N hN
  have hn : p ≤ (n:ℝ) := Nat.le_ceil _
  have hn' : (n:ℝ) ≤ 2*p := by have he := Nat.ceil_lt_add_one (show 0 ≤ p by linarith); unfold n; linarith
  have hn1 : 1 ≤ n := by exact_mod_cast (show (1:ℝ) ≤ n from hp.trans hn)
  have hn0 : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hlam : 1 ≤ lam := by unfold lam; nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hL)]
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  have he : Real.exp L=2*(N:ℝ) := by unfold L logScale RepulsiveChaos.logScale; rw [Real.exp_log (by positivity)]
  have he3 : 6*(N:ℝ) ≤ Real.exp (3*L) := by
    rw [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.exp_natCast_mul,he]
    norm_num
    nlinarith [mul_nonneg (show 0 ≤ (N:ℝ)^2-1 by nlinarith) (show 0 ≤ (N:ℝ) by positivity)]
  have he2 : (6:ℝ) ≤ Real.exp (2*L) := by
    rw [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.exp_natCast_mul,he]
    norm_num
    nlinarith
  refine ⟨n,hn1,hn',lam,hlam,rfl,?_⟩
  have hp' : (6*(N:ℝ))^n ≤ Real.exp ((n:ℝ)*(3*L)) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by positivity) he3 n
  calc
    _ ≤ Real.exp (2*L)*Real.exp ((n:ℝ)*(3*L))*Real.exp (-(n*lam)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul he2 hp' (by positivity) (by positivity)) (by positivity)
    _ = Real.exp (2*L+(n:ℝ)*(3*L)-(n:ℝ)*lam) := by rw [←Real.exp_add,←Real.exp_add] <;> ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      unfold lam
      have hnL : L ≤ (n:ℝ)*L := by
        simpa using mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ n by exact_mod_cast hn1) (by linarith : 0 ≤ L)
      have haL := mul_le_mul_of_nonneg_left hL (show 0 ≤ a*(n:ℝ) by positivity)
      have hap := mul_le_mul_of_nonneg_left hn ha.le
      change 2*L+(n:ℝ)*(3*L)-(n:ℝ)*((a+10)*L) ≤ -a*p
      nlinarith only [hnL,haL,hap,show 0 ≤ L by linarith]

/-- With the full conditional variance absorbed by t_*², a
logarithmic multiple of t_* suffices for the centred near rows. -/
theorem light_near_threshold (a L ts lam σ : ℝ) (ha : 0 < a) (hL : 1 ≤ L) (ht : 0 < ts)
    (hlam : 1 ≤ lam) (he : lam=(a+10)*L) (hσ : 0 ≤ σ) (hσ' : σ ≤ ts^2) :
    3*(Real.sqrt (2*σ*lam)+2*ts*lam)+ts ≤ (12*(a+10)+1)*L*ts := by
  have h1 : 0 ≤ 2*ts*lam := by positivity
  have h2 : 2*σ*lam ≤ (2*ts*lam)^2 := by
    have h:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ' (show 0 ≤ (2:ℝ) by norm_num)) (by linarith : 0 ≤ lam)
    have he := mul_nonneg (sq_nonneg ts) (mul_nonneg (by linarith : 0 ≤ lam) (by linarith : 0 ≤ 4*lam-2))
    nlinarith only [h,he]
  have hsq := Real.sqrt_le_iff.mpr ⟨h1,h2⟩
  have htL := mul_le_mul_of_nonneg_right hL ht.le
  rw [he] at hsq ⊢
  nlinarith only [hsq,htL]

end ChaosF.Proofs
