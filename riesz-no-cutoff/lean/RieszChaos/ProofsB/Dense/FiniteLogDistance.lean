module

public import RieszChaos.ProofsB.Dense.LogCharacteristic
public import RieszChaos.ProofsB.Dense.InverseBallistic

/-! # A priori finiteness of the global log distance of two Vlasov profiles -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set

theorem dense_log_transport_identity {T : ℝ} {x : FixedDatumRaw}
    (hx : IsFiniteFixedDatum 1 T x) {Φ : ℝ→ℝ→Phase→Phase}
    (hΦ : DenseShortFrame 2 T (fixedDatumProfile x) Φ) {t : ℝ}
    (ht : t∈fixedTimeInterval T) (z : Phase) :
    Real.log (fixedDatumProfile x t z) =
      Real.log (fixedDatumProfile x 0 (Φ 0 t z)) := by
  let f := fixedDatumProfile x
  let u := Φ 0 t z
  let g := fun s=>Real.log (f s (Φ s 0 u))
  have h0 : (0:ℝ)∈fixedTimeInterval T := ⟨le_rfl,hx.hT.le⟩
  have hDer (s : ℝ) (hs : s∈fixedTimeInterval T) :
      HasDerivWithinAt g 0 (fixedTimeInterval T) s := by
    simpa only [g,f,sub_self,inner_zero_right] using dense_log_on_vlasov_characteristic hx hΦ hs u
  have H := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hDer
    (fun _ _ => by simp) h0 ht
  have he : g t = g 0 := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using H))
  have ht' : Φ t 0 u=z :=
    (hΦ.composition t ht 0 h0 t ht z).trans
      (hΦ.identity t ht z)
  have h0' : Φ 0 0 u=u := hΦ.identity 0 h0 u
  simpa only [g,f,ht',h0'] using he

/-- The ballistic velocity cancels in a comparison of the two inverse
flows. Uniformly bounded fields and a Lipschitz initial log profile then
give a finite uniform log-distance even at unbounded phase velocities. -/
theorem dense_vlasov_finite_log_distance {T : ℝ} {x y : FixedDatumRaw}
    (hx : IsFiniteFixedDatum 1 T x) (hy : IsFiniteFixedDatum 1 T y)
    {Φ Ψ : ℝ→ℝ→Phase→Phase}
    (hΦ : DenseShortFrame 2 T (fixedDatumProfile x) Φ)
    (hΨ : DenseShortFrame 2 T (fixedDatumProfile y) Ψ)
    (C A L : ℝ) (hC : 0  ≤  C) (hL : 0  ≤  L)
    (hE₁ : ∀ s∈fixedTimeInterval T, ∀ z, ‖rieszField 2 (fixedDatumProfile x) s z‖  ≤  C)
    (hE₂ : ∀ s∈fixedTimeInterval T, ∀ z, ‖rieszField 2 (fixedDatumProfile y) s z‖  ≤  C)
    (hInit : ∀ z, |Real.log (fixedDatumProfile x 0 z)-Real.log (fixedDatumProfile y 0 z)|  ≤  A)
    (hLip : ∀ z w, |Real.log (fixedDatumProfile y 0 z)-Real.log (fixedDatumProfile y 0 w)|
       ≤  L*‖z-w‖) :
    ∀ t∈fixedTimeInterval T, ∀ z,
      |Real.log (fixedDatumProfile x t z)-Real.log (fixedDatumProfile y t z)|
         ≤  A+L*(2*C*T*max 1 T) := by
  intro t ht z
  rw [dense_log_transport_identity hx hΦ ht z,dense_log_transport_identity hy hΨ ht z]
  let a := Φ 0 t z
  let b := Ψ 0 t z
  let q : Phase := (z.1-t • z.2,z.2)
  have hf : ‖a-q‖  ≤  C*T*max 1 T := dense_inverse_ballistic_error hx.hT.le hΦ C hC hE₁ ht z
  have hg : ‖b-q‖  ≤  C*T*max 1 T := dense_inverse_ballistic_error hy.hT.le hΨ C hC hE₂ ht z
  have hab : ‖a-b‖  ≤  2*C*T*max 1 T := by
    have he : a-b=(a-q)-(b-q) := by abel
    rw [he]
    exact (norm_sub_le _ _).trans (by linarith only [hf,hg])
  let g₀ := fun q=>Real.log (fixedDatumProfile y 0 q)
  let f₀ := fun q=>Real.log (fixedDatumProfile x 0 q)
  change |f₀ a-g₀ b| ≤ _
  rw [show f₀ a-g₀ b=(f₀ a-g₀ a)+(g₀ a-g₀ b) by ring]
  exact (abs_add_le _ _).trans (add_le_add (hInit a)
    ((hLip a b).trans (mul_le_mul_of_nonneg_left hab hL)))

end RieszChaos.ProofsB
