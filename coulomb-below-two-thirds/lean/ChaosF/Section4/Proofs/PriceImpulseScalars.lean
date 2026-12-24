module
public import ChaosF.Section4.Proofs.PriceImpulseRows

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

theorem price_omega_range {N : ℕ} (I : Step N) (E : Env) {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    (hN : 2≤N) (hI : I.Scales) :
    1≤Omega (E.ε N) I.h N ∧ Omega (E.ε N) I.h N≤2*(N:ℝ)^2 := by
  obtain ⟨hh,hh1,_,_,_⟩ := miss_step_scales I hN hI
  obtain ⟨he,he1,heN⟩ := price_core_range E hE hN
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hp : 1≤likelihoodScale N := Real.one_le_rpow hn1 (by norm_num [eta])
  let X := I.h^5*charge N^2/(likelihoodScale N*(E.ε N)^6)
  have hX : 0≤X := by unfold X charge; positivity
  have hXb : X≤(N:ℝ)^4 := by
    have he' : (N:ℝ)⁻¹≤E.ε N := by simpa only [Real.rpow_neg_one] using heN
    have hs := pow_le_one₀ hh.le hh1 (n:=5)
    unfold X
    apply (div_le_iff₀ (by positivity : 0<likelihoodScale N*(E.ε N)^6)).2
    calc
      _ ≤ charge N^2 := mul_le_of_le_one_left (sq_nonneg _) hs
      _ = (N:ℝ)^4*((N:ℝ)⁻¹)^6 := by unfold charge; field_simp
      _ ≤ (N:ℝ)^4*(E.ε N)^6 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he' 6) (by positivity)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hp (show 0≤(N:ℝ)^4*(E.ε N)^6 by positivity)]
  have hpow : X^(1/4:ℝ)≤(N:ℝ) := by
    calc
      _ ≤ ((N:ℝ)^4)^(1/4:ℝ) := Real.rpow_le_rpow hX hXb (by norm_num)
      _ = _ := by rw [←Real.rpow_natCast_mul hn.le]; norm_num
  unfold Omega
  change 1≤1+X^(1/4:ℝ) ∧ 1+X^(1/4:ℝ)≤2*(N:ℝ)^2
  exact ⟨le_add_of_nonneg_right (Real.rpow_nonneg hX _),by nlinarith⟩

theorem price_sum_envelope {N : ℕ} (hN : 2≤N) (h C : ℝ) (hh : 0<h) (hh1 : h≤1)
    (hNh : 1≤(N:ℝ)*h) (hC : 0≤C) (m : ℕ) (s : Fin N → ℝ) (hs : ∀ i,0 ≤ s i)
    (h₂ : ∑ i,s i^2≤C*logScale N^m*h) :
    ∑ i,(s i+charge N*h)≤(C+2)*logScale N^m*Real.sqrt ((N:ℝ)*h) := by
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hL : 1≤logScale N := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hL,_⟩ := coarse_scale_bounds N hN; exact hL
  let L := logScale N^m
  have hL1 : 1≤L := one_le_pow₀ hL
  have hR : 1≤Real.sqrt ((N:ℝ)*h) := by rw [Real.le_sqrt (by norm_num) (by positivity)]; simpa using hNh
  have hR2 := Real.sq_sqrt (show 0≤(N:ℝ)*h by positivity)
  have hS : 0≤∑ i,s i := sum_nonneg fun i _ => hs i
  have hsq : (∑ i,s i)^2≤(N:ℝ)*(∑ i,s i^2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin N)) (fun _ => (1:ℝ)) s
    simpa using h
  have hCL : C*L≤((C+1)*L)^2 := by
    have h1 : C≤(C+1)^2 := by nlinarith
    have h2 : L≤L^2 := by nlinarith
    have h3 := mul_le_mul h1 h2 (by positivity : 0≤L) (sq_nonneg (C+1))
    nlinarith
  have hS2 : (∑ i,s i)≤(C+1)*L*Real.sqrt ((N:ℝ)*h) := by
    apply (pow_le_pow_iff_left₀ hS (by positivity) (by norm_num : (2:ℕ)≠0)).mp
    calc
      _ ≤ (N:ℝ)*(C*L*h) := hsq.trans (mul_le_mul_of_nonneg_left h₂ hn.le)
      _ = C*L*((N:ℝ)*h) := by ring
      _ ≤ ((C+1)*L)^2*((N:ℝ)*h) := mul_le_mul_of_nonneg_right hCL (by positivity)
      _ = _ := by rw [mul_pow,mul_pow,hR2]; ring
  have hq : (N:ℝ)*charge N=1 := by unfold charge; field_simp
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [show (N:ℝ)*(charge N*h)=h by rw [←mul_assoc,hq,one_mul]]
  have hlow : h≤L*Real.sqrt ((N:ℝ)*h) := by nlinarith
  change _≤(C+2)*L*Real.sqrt ((N:ℝ)*h)
  calc
    _ ≤ (C+1)*L*Real.sqrt ((N:ℝ)*h)+L*Real.sqrt ((N:ℝ)*h) := add_le_add hS2 hlow
    _ = _ := by ring

theorem price_inner_large {N : ℕ} (I : Step N) (hN : 2≤N) (hI : I.Inner) :
    1≤(N:ℝ)*I.h ∧ (N:ℝ)⁻¹≤I.h := by
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have h1 : (N:ℝ)^(-1:ℝ)≤I.h := by
    rw [hI.1,scH,powScale]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  rw [Real.rpow_neg_one] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hn.le
  rw [mul_inv_cancel₀ hn.ne'] at h2
  exact ⟨h2,h1⟩

/-- The number of omitted labels is polynomial-logarithmic times p; the
number of possible lists costs O_L(p) in the exponent. -/
theorem price_list_cost (N d : ℕ) (hN : 2≤N) (D : ℝ) (hD : 0≤D) (m : ℕ)
    (hd : (d:ℝ)≤D*logScale N^m*likelihoodScale N+1) :
    ((2*((N:ℝ)+1))^d)≤Real.exp (2*(D+1)*logScale N^(m+1)*likelihoodScale N) := by
  have hn : (2:ℝ)≤N := by exact_mod_cast hN
  have hp : 1≤likelihoodScale N := Real.one_le_rpow (by linarith) (by norm_num [eta])
  have hL : 1≤logScale N := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hL,_⟩ := coarse_scale_bounds N hN; exact hL
  have hL' : 1≤logScale N^m := one_le_pow₀ hL
  have hlog : Real.exp (logScale N)=2*N := by unfold logScale RepulsiveChaos.logScale; exact Real.exp_log (by positivity)
  have hb : 2*((N:ℝ)+1)≤Real.exp (2*logScale N) := by
    rw [show Real.exp (2*logScale N)=Real.exp (logScale N)^2 by rw [←Real.exp_natCast_mul]; norm_num,hlog]
    nlinarith
  have hd' : (d:ℝ)≤(D+1)*logScale N^m*likelihoodScale N := by
    have h := mul_le_mul hL' hp (by norm_num) (by positivity)
    nlinarith
  calc
    _ ≤ Real.exp (2*logScale N)^d := pow_le_pow_left₀ (by positivity) hb _
    _ = Real.exp ((d:ℝ)*(2*logScale N)) := by rw [Real.exp_natCast_mul]
    _ ≤ _ := Real.exp_le_exp.mpr (by rw [pow_succ]; nlinarith [mul_le_mul_of_nonneg_right hd' (show 0≤2*logScale N by positivity)])
end ChaosF.Proofs
