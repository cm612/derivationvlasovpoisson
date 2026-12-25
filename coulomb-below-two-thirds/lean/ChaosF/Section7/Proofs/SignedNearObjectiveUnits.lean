module
public import ChaosF.Section7.Proofs.SignedNearMomentScale
public import ChaosF.Section7.Proofs.SignedColourCapScale

@[expose] public section
namespace ChaosF.S7
open S6 ChaosF.Proofs
open scoped ENNReal

/-- Unwrap the colour bounds into the physical linear and squared
impulse units. In the flag cost the projection cap is applied before
comparing with the squared impulse unit. -/
theorem signed_near_objective_units {N m : ℕ} (L : Restart N) (hL : L.Outer) (hN : 2 ≤ N)
    (K C s W E : ℝ) (hK : 0 ≤ K) (hC : 0 ≤ C) (hs : 0<s) (hW : 0 ≤ W) (hE : 0 ≤ E)
    (hE₁ : s*E ≤ 4*(s*W)*L.sq) (hE₂ : (T0 L)*(s*E) ≤ 4*(s*W)*L.sq^2) :
    let A := L.sq
    let p := T0 L
    let ℓ := logScale N
    let δ := ((N:ℝ)^4)⁻¹
    let σ := Real.sqrt ((N:ℝ)*(K*C*charge N^2*L.I.h*(1+|Real.log (rr L)|)^3))
    let B := (2:ℝ)^(m+5)*(32+32*K*C)
    ∀ X₁ X₂ X₃ : ℝ,
      ENNReal.ofReal X₁  ≤  (2:ℝ≥0∞)^(m+2)*(ENNReal.ofReal (W*(Real.sqrt 2*σ)+E)+
          ENNReal.ofReal (W*(2*(N:ℝ)*p))*ENNReal.ofReal δ) →
      ENNReal.ofReal X₂  ≤  (2:ℝ≥0∞)^(m+5)*(ENNReal.ofReal (W*(2*σ^2)+(2*p)*E)+
          ENNReal.ofReal (W*(2*(N:ℝ)*p)^2)*ENNReal.ofReal δ) →
      ENNReal.ofReal X₃  ≤  (2:ℝ≥0∞)^(m+2)*(ENNReal.ofReal (W*(σ^2/p)+E)+
          ENNReal.ofReal (W*((N:ℝ)*p))*ENNReal.ofReal δ) →
      s*X₁  ≤  B*ℓ^3*(s*W)*A ∧ s*X₂  ≤  B*ℓ^3*(s*W)*A^2 ∧ p*(s*X₃)  ≤  B*ℓ^3*(s*W)*A^2 := by
  dsimp only
  intro X₁ X₂ X₃ hX₁ hX₂ hX₃
  let A := L.sq
  let p := T0 L
  let ℓ := logScale N
  let δ := ((N:ℝ)^4)⁻¹
  let σ := Real.sqrt ((N:ℝ)*(K*C*charge N^2*L.I.h*(1+|Real.log (rr L)|)^3))
  let z := 8*K*C
  have hNt : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hh : 0<L.I.h := by rw [hL.1]; unfold sch1 powScale; positivity
  have hp : 0<p := by unfold p T0 scGam powScale Restart.sq charge; positivity
  have hℓ : 1 ≤ ℓ := (coarse_scale_bounds N hN).2.2.2.2.2.2.2.2.2.2.2.1
  have hℓ₀ : 0 ≤ ℓ := by linarith
  have hℓ₃ : 1 ≤ ℓ^3 := one_le_pow₀ hℓ
  have hz : 0 ≤ z := by unfold z; positivity
  obtain ⟨_,hM,_⟩ := signed_near_moment_scale L hL hN K C hK hC
  have hσ₀ : 0 ≤ σ := Real.sqrt_nonneg _
  have hσ₂ : σ^2 ≤ z*ℓ^3*A^2 := by unfold σ; rw [Real.sq_sqrt (by positivity)]; exact hM
  have hσ₁ : σ ≤ (z+1)*ℓ^3*A := by
    have h1 : z ≤ (z+1)^2 := by nlinarith
    have h2 : ℓ^3 ≤ ℓ^3*ℓ^3 := le_mul_of_one_le_right (by positivity) hℓ₃
    have h3 : σ^2 ≤ ((z+1)*ℓ^3*A)^2 := hσ₂.trans (by
      calc
        _  ≤  ((z+1)^2*(ℓ^3*ℓ^3))*A^2 := by gcongr
        _ = _ := by ring)
    exact (sq_le_sq₀ hσ₀ (by positivity)).mp h3
  have hs₂ : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hσlin : Real.sqrt 2*σ ≤ 2*(z+1)*ℓ^3*A := by
    exact (mul_le_mul hs₂ hσ₁ hσ₀ (by positivity)).trans_eq (by ring)
  obtain ⟨hCap₁,hCap₂,hCap₃⟩ := signed_colour_cap_scale (show 1 ≤ N by omega) L (s*W) (by positivity)
  have hReal (k : ℕ) (x u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
      (h : ENNReal.ofReal x ≤ (2:ℝ≥0∞)^k*(ENNReal.ofReal u+ENNReal.ofReal v*ENNReal.ofReal δ)) :
      x ≤ (2:ℝ)^k*(u+v*δ) := by
    have hh : ENNReal.ofReal (2:ℝ)=(2:ℝ≥0∞) := by norm_num
    rw [←ENNReal.ofReal_mul hv,←ENNReal.ofReal_add hu (mul_nonneg hv hδ),
      ←hh,←ENNReal.ofReal_pow (by norm_num),←ENNReal.ofReal_mul (by positivity)] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  have h₁ := hReal _ _ _ _ (by positivity) (by positivity) hX₁
  have h₂ := hReal _ _ _ _ (by positivity) (by positivity) hX₂
  have h₃ := hReal _ _ _ _ (by positivity) (by positivity) hX₃
  have hPow : (2:ℝ)^(m+2) ≤ (2:ℝ)^(m+5) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h1' : s*(W*(Real.sqrt 2*σ)+E+W*(2*(N:ℝ)*p)*δ)
       ≤  (32+32*K*C)*ℓ^3*(s*W)*A := by
    rw [mul_add,mul_add,show s*(W*(Real.sqrt 2*σ))=(s*W)*(Real.sqrt 2*σ) by ring,
      show s*(W*(2*(N:ℝ)*p)*δ)=δ*((s*W)*(2*(N:ℝ)*p)) by ring]
    have hsum := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hσlin (show 0 ≤ s*W by positivity)) hE₁) hCap₁
    have hbase : (s*W)*A ≤ ℓ^3*(s*W)*A := by
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) hℓ₃) hA
    refine hsum.trans ?_
    calc
      _ ≤ (s*W)*(2*(z+1)*ℓ^3*A)+4*(ℓ^3*(s*W)*A)+2*(ℓ^3*(s*W)*A) := by
        rw [show 4*(s*W)*A=4*((s*W)*A) by ring,show 2*(s*W)*A=2*((s*W)*A) by ring]
        exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hbase (by norm_num)))
          (mul_le_mul_of_nonneg_left hbase (by norm_num))
      _ = (2*z+8)*(ℓ^3*(s*W)*A) := by ring
      _ ≤ _ := by
        rw [show (32+32*K*C)*ℓ^3*(s*W)*A=(4*z+32)*(ℓ^3*(s*W)*A) by unfold z; ring]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h2' : s*(W*(2*σ^2)+(2*p)*E+W*(2*(N:ℝ)*p)^2*δ)
       ≤  (32+32*K*C)*ℓ^3*(s*W)*A^2 := by
    rw [mul_add,mul_add,show s*(W*(2*σ^2))=(2*s*W)*σ^2 by ring,
      show s*((2*p)*E)=2*(p*(s*E)) by ring,
      show s*(W*(2*(N:ℝ)*p)^2*δ)=δ*((s*W)*(2*(N:ℝ)*p)^2) by ring]
    have hsum := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hσ₂ (show 0 ≤ 2*s*W by positivity))
      (mul_le_mul_of_nonneg_left hE₂ (by norm_num : (0:ℝ) ≤ 2))) hCap₂
    have hbase : (s*W)*A^2 ≤ ℓ^3*(s*W)*A^2 := by
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) hℓ₃) (sq_nonneg _)
    refine hsum.trans ?_
    calc
      _ ≤ (2*s*W)*(z*ℓ^3*A^2)+8*(ℓ^3*(s*W)*A^2)+4*(ℓ^3*(s*W)*A^2) := by
        rw [show 2*(4*(s*W)*A^2)=8*((s*W)*A^2) by ring,
          show 4*(s*W)*A^2=4*((s*W)*A^2) by ring]
        exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hbase (by norm_num)))
          (mul_le_mul_of_nonneg_left hbase (by norm_num))
      _ = (2*z+12)*(ℓ^3*(s*W)*A^2) := by ring
      _ ≤ _ := by
        rw [show (32+32*K*C)*ℓ^3*(s*W)*A^2=(4*z+32)*(ℓ^3*(s*W)*A^2) by unfold z; ring]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h3' : p*(s*(W*(σ^2/p)+E+W*((N:ℝ)*p)*δ))
       ≤  (32+32*K*C)*ℓ^3*(s*W)*A^2 := by
    rw [mul_add,mul_add,mul_add,mul_add,
      show p*(s*(W*(σ^2/p)))=(s*W)*σ^2 by field_simp,
      show p*(s*(W*((N:ℝ)*p)*δ))=p*(δ*((s*W)*((N:ℝ)*p))) by ring]
    have hsum := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hσ₂ (show 0 ≤ s*W by positivity)) hE₂) hCap₃
    have hbase : (s*W)*A^2 ≤ ℓ^3*(s*W)*A^2 := by
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) hℓ₃) (sq_nonneg _)
    refine hsum.trans ?_
    calc
      _ ≤ (s*W)*(z*ℓ^3*A^2)+4*(ℓ^3*(s*W)*A^2)+ℓ^3*(s*W)*A^2 := by
        rw [show 4*(s*W)*A^2=4*((s*W)*A^2) by ring]
        exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hbase (by norm_num))) hbase
      _ = (z+5)*(ℓ^3*(s*W)*A^2) := by ring
      _ ≤ _ := by
        rw [show (32+32*K*C)*ℓ^3*(s*W)*A^2=(4*z+32)*(ℓ^3*(s*W)*A^2) by unfold z; ring]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  refine ⟨?_,?_,?_⟩
  · calc
      _  ≤  s*((2:ℝ)^(m+2)*(W*(Real.sqrt 2*σ)+E+W*(2*(N:ℝ)*p)*δ)) := mul_le_mul_of_nonneg_left h₁ hs.le
      _ = (2:ℝ)^(m+2)*(s*(W*(Real.sqrt 2*σ)+E+W*(2*(N:ℝ)*p)*δ)) := by ring
      _  ≤  (2:ℝ)^(m+5)*((32+32*K*C)*ℓ^3*(s*W)*A) :=
        mul_le_mul hPow h1' (by positivity) (by positivity)
      _ = _ := by ring
  · calc
      _  ≤  s*((2:ℝ)^(m+5)*(W*(2*σ^2)+(2*p)*E+W*(2*(N:ℝ)*p)^2*δ)) := mul_le_mul_of_nonneg_left h₂ hs.le
      _ = (2:ℝ)^(m+5)*(s*(W*(2*σ^2)+(2*p)*E+W*(2*(N:ℝ)*p)^2*δ)) := by ring
      _  ≤  _ := (mul_le_mul_of_nonneg_left h2' (by positivity : (0:ℝ) ≤ 2^(m+5))).trans_eq (by ring)
  · calc
      _  ≤  p*(s*((2:ℝ)^(m+2)*(W*(σ^2/p)+E+W*((N:ℝ)*p)*δ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃ hs.le) hp.le
      _ = (2:ℝ)^(m+2)*(p*(s*(W*(σ^2/p)+E+W*((N:ℝ)*p)*δ))) := by ring
      _  ≤  (2:ℝ)^(m+5)*((32+32*K*C)*ℓ^3*(s*W)*A^2) :=
        mul_le_mul hPow h3' (by positivity) (by positivity)
      _ = _ := by ring

end ChaosF.S7
