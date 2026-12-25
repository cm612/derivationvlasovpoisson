module

public import RieszChaos.ProofsB.InfoData.VariantGridCount
public import RieszChaos.ProofsB.InfoData.VariantBufferedEntry

/-! # One-scale contribution from buffered crossing mass -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Metric
open scoped ENNReal

/-- A crossing region of mass (v t r^2), with a uniform cell-kernel
lower bound (L/(64r)), contributes (cL^2t) to the squared Frobenius
sum. The coefficient depends only on common density and mass bounds. -/
noncomputable def w1_variantEntry (f : ℝ  →  Phase  →  ℝ) (J : Phase  →  Phase  →  ℝ) (m : ℕ) (a b : Phase) : ℝ :=
  ∫ p : Phase×Phase,bumpAt m a p.1*bumpAt m b p.2*J p.1 p.2 ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))

theorem w1_variant_encounter_count {f : ℝ  →  Phase  →  ℝ}
    [IsFiniteMeasure (vlasovMeasure f 0)] (J : Phase  →  Phase  →  ℝ) (α Bnd : ℝ) (hBnd : 0 ≤ Bnd)
    {m : ℕ} (hm : 1  ≤  m) {R F f₀ v L t r : ℝ}
    (hR : 0  ≤  R) (hF : 0 < F) (hf₀ : 0 < f₀) (hv : 0 < v) (hL : 0 < L)
    (ht : 0 < t) (hr : 0 < r)
    (hupper : ∀ q ∈ closedBall (0 : Phase) (2*R+5), f 0 q  ≤  F)
    (hlow : ∀ q ∈ closedBall (0 : Phase) (2*R+5), f₀  ≤  f 0 q)
    (hJm : AEStronglyMeasurable (fun p : Phase × Phase =>
      J p.1 p.2)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)))
    {U : Set (Phase × Phase)} (hU : MeasurableSet U)
    (hBound : ∀ p ∈ U, ‖p.1‖  ≤  R ∧ ‖p.2‖  ≤  R)
    (hVol : ENNReal.ofReal (v*(t*r^2))  ≤  ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) U)
    (hGood : ∀ p ∈ U, ∀ z z' : Phase, dist z p.1  ≤  2/(m:ℝ)  → 
      dist z' p.2  ≤  2/(m:ℝ)  → 
      (L/128)*r^(1-α)  ≤  J z z' ∧ |J z z'| ≤ Bnd) :
    (v*(f₀*tbW^2/4^6)^4/(128^2*(F^2*tbW^4)))*L^2*t*r^(4-2*α)  ≤ 
      ∑ ab ∈ tbCountSet (tbCentres R m) U m, (w1_variantEntry f J m ab.1 ab.2)^2 := by
  classical
  have hmR : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hW := tbW_pos
  let S := tbCountSet (tbCentres R m) U m
  let K := F^2*tbW^4
  let Z := (1/(m:ℝ))^12
  let M := f₀*tbW^2/4^6
  let Q := (L/128)*r^(1-α)*(M*(1/(m:ℝ))^3)^2
  have hK : 0 < K := by dsimp [K]; positivity
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hQ : 0  ≤  Q := by dsimp [Q]; positivity
  have hC : ∀ a ∈ tbCentres R m, a ∈ closedBall (0:Phase) (2*R+4) :=
    fun a ha => tb_centres_mem_ball hR hm ha
  have hcov : ∀ p : Phase, ‖p‖  ≤  R  →  ∃ c ∈ tbCentres R m, dist p c  ≤  1/m :=
    fun p hp => tb_cover hR (by omega) p ((norm_fst_le p).trans hp) ((norm_snd_le p).trans hp)
  have hcount : v*(t*r^2)  ≤  (S.card:ℝ)*K*Z :=
    w1_variant_count hm hR hC hcov hU hBound hF.le hupper hVol
  have hmass (a : Phase) (ha : a ∈ tbCentres R m) :
      M*(1/(m:ℝ))^3  ≤  ∫ z, bumpAt m a z ∂(vlasovMeasure f 0) :=
    w1_variant_mass_ge hR hf₀.le hlow hm (hC a ha)
  have hsq (ab) (hab : ab ∈ S) : Q^2  ≤  (w1_variantEntry f J m ab.1 ab.2)^2 := by
    obtain ⟨hab',p,hp,hpa,hpb⟩ := Finset.mem_filter.mp hab
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab'
    have H := hGood p hp
    have hclose (z z' : Phase) (hz : dist z ab.1<1/(2*(m:ℝ))) (hz' : dist z' ab.2<1/(2*(m:ℝ))) :
        (L/128)*r^(1-α) ≤ J z z' ∧ |J z z'| ≤ Bnd := by
      have h₁ := dist_triangle z ab.1 p.1
      have h₂ := dist_triangle z' ab.2 p.2
      rw [dist_comm ab.1 p.1] at h₁
      rw [dist_comm ab.2 p.2] at h₂
      have hcoef : 1/(2*(m:ℝ))+1/(m:ℝ) ≤ 2/(m:ℝ) := by field_simp <;> nlinarith
      exact H z z' (by linarith) (by linarith)
    have hentry := w1_buffered_entry_lower (f:=f) J hJm hBnd hm
      (a:=ab.1) (b:=ab.2) (gain:=(L/128)*r^(1-α))
      (fun z z' hz hz'=>(hclose z z' hz hz').1) (fun z z' hz hz'=>(hclose z z' hz hz').2)
    have hM₀ : 0  ≤  M*(1/(m:ℝ))^3 := by positivity
    have hp' := mul_le_mul (hmass ab.1 ha) (hmass ab.2 hb) hM₀ (hM₀.trans (hmass ab.1 ha))
    rw [← sq] at hp'
    apply pow_le_pow_left₀ hQ _ 2
    exact (mul_le_mul_of_nonneg_left hp' (by positivity : 0  ≤  (L/128)*r^(1-α))).trans (by
      rw [← mul_assoc]; exact hentry)
  have hs := Finset.card_nsmul_le_sum S (fun ab => (w1_variantEntry f J m ab.1 ab.2)^2) (Q^2) hsq
  rw [nsmul_eq_mul] at hs
  calc
    _ = (v*(t*r^2))*Q^2/(K*Z) := by
      have hpow : r^2*(r^(1-α))^2=r^(4-2*α) := by
        rw [←Real.rpow_natCast r 2,←Real.rpow_natCast (r^(1-α)) 2,←Real.rpow_mul hr.le,←Real.rpow_add hr]
        congr 1; push_cast; ring
      dsimp [Q,M,K,Z]
      rw [←hpow]
      field_simp
      <;> ring
    _  ≤  (S.card:ℝ)*Q^2 := by
      rw [div_le_iff₀ (mul_pos hK hZ)]
      have H := mul_le_mul_of_nonneg_right hcount (sq_nonneg Q)
      convert H using 1 <;> ring
    _  ≤  _ := hs

end RieszChaos.ProofsB
