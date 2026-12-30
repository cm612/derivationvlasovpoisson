module

public import RieszChaos.ProofsB.Dense.LogCharacteristic
public import RieszChaos.ProofsB.Dense.LogStabilityBootstrap
public import RieszChaos.ProofsB.InfoData.PerturbParamFieldStability

/-! # Stability of the actual Coulomb–Vlasov logarithmic densities -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set
open scoped RealInnerProductSpace

/-- Exact short-time log-stability estimate for finite-regularity data.
An a priori finite global log distance is explicit; it can be obtained
from the inverse-flow displacement and initial logarithmic Lipschitz
bounds. There is no assumed smallness of that finite bound. -/
theorem dense_vlasov_log_stability {T : ℝ} {x y : FixedDatumRaw}
    (hx : IsFiniteFixedDatum 1 T x) (hy : IsFiniteFixedDatum 1 T y)
    {Φ : ℝ→ℝ→Phase→Phase} (hΦ : DenseShortFrame 2 T (fixedDatumProfile x) Φ)
    (R Q A : ℝ) (hR : 0 ≤ R) (hQ : 0 ≤ Q) (hK : ((8*Real.pi*R+2)*Q)*T ≤ 1/2)
    (hρx : ∀ t∈fixedTimeInterval T, ∀ z, |spatialDensity (fixedDatumProfile x) t z| ≤ R)
    (hρy : ∀ t∈fixedTimeInterval T, ∀ z, |spatialDensity (fixedDatumProfile y) t z| ≤ R)
    (hscore : ∀ t∈fixedTimeInterval T, ∀ z, ‖velocityScore (fixedDatumProfile y) t z‖ ≤ Q)
    (hInit : ∀ z, |Real.log (fixedDatumProfile x 0 z)-Real.log (fixedDatumProfile y 0 z)| ≤ A)
    (hFinite : ∃ B : ℝ, ∀ t∈fixedTimeInterval T, ∀ z,
      |Real.log (fixedDatumProfile x t z)-Real.log (fixedDatumProfile y t z)| ≤ B) :
    ∀ t∈fixedTimeInterval T, ∀ z,
      |Real.log (fixedDatumProfile x t z)-Real.log (fixedDatumProfile y t z)| ≤ 2*A := by
  let f := fixedDatumProfile x
  let g := fixedDatumProfile y
  let Δ := fun t z=>Real.log (f t z)-Real.log (g t z)
  let B := fun t z=> -inner ℝ (velocityScore g t (Φ t 0 z))
    (rieszField 2 f t (position (Φ t 0 z))-rieszField 2 g t (position (Φ t 0 z)))
  let K := (8*Real.pi*R+2)*Q
  have hK₀ : 0 ≤ K := by dsimp [K]; positivity
  have h0 : (0:ℝ)∈fixedTimeInterval T := ⟨le_rfl,hx.hT.le⟩
  refine dense_log_transport_bootstrap Δ (fun t=>Φ t 0) T K A hx.hT.le hK₀ hK
    ?_ hInit hFinite B ?_ ?_
  · intro t ht z
    exact ⟨Φ 0 t z,(hΦ.composition t ht 0 h0 t ht z).trans
      (hΦ.identity t ht z)⟩
  · intro z t ht
    have hf := dense_log_on_vlasov_characteristic hx hΦ ht z
    have hg := dense_log_on_vlasov_characteristic hy hΦ ht z
    have hf₀ : HasDerivWithinAt (fun s=>Real.log (f s (Φ s 0 z))) 0
        (fixedTimeInterval T) t := by simpa using hf
    convert hf₀.sub hg using 1 <;> first | rfl | simp [Δ,B,g,f,Pi.sub_apply,fixedTimeInterval]
  · intro t ht z M hM hBound
    have hE := w1_field_log_stability ht hR hM hx.classical hy.classical
      (hx.positive t ht) (hy.positive t ht) (hx.mass_one t ht) (hy.mass_one t ht)
      (hρx t ht) (hρy t ht) (hBound t ht)
    dsimp [B,K]
    rw [abs_neg]
    exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul
      (hscore t ht _) (hE _) (norm_nonneg _) hQ).trans_eq (by ring))

end RieszChaos.ProofsB
