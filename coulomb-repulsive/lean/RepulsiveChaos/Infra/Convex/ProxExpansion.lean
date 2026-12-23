module

public import RepulsiveChaos.Infra.Convex.ProxRegular
public import RepulsiveChaos.Infra.Convex.ProxSymmetry

/-! Uniform local control of all proximal lifts at a point of unique support. -/

@[expose] public section
namespace RepulsiveChaos.ConvexProof

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace

/-- All proximal lifts approach the unique lifted mark. A closed set of
bounded marks outside a prescribed neighborhood has compact image avoiding the base point. -/
theorem proximal_lift_local {d : ℕ} {φ : Space d → ℝ} (hφ : ConvexLip φ)
    {P : Space d → Space d} (hP : LipschitzWith 1 P)
    (hprox : ∀ y, y - P y ∈ supportSlopes φ (P y) ∧
      ∀ x, y-x ∈ supportSlopes φ x → x = P y)
    {x ξ : Space d} (hξ : supportSlopes φ x = {ξ}) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ y, ‖y-x‖ ≤ r → ∀ ζ ∈ supportSlopes φ y, ‖(y+ζ)-(x+ξ)‖ < ε := by
  let K := Metric.closedBall (0 : Space d) (‖x‖+2) ∩ (Metric.ball (x+ξ) ε)ᶜ
  have hc : IsCompact (Metric.closedBall (0 : Space d) (‖x‖+2)) := isCompact_closedBall _ _
  have hK : IsCompact K := hc.inter_right Metric.isOpen_ball.isClosed_compl
  have hnot : x ∈ (P '' K)ᶜ := by
    intro hx
    obtain ⟨w,hw,hPw⟩ := hx
    have hs := (hprox w).1
    rw [hPw,hξ,mem_singleton_iff] at hs
    have he : w = x+ξ := by rw [← hs]; abel
    exact hw.2 (he.symm ▸ Metric.mem_ball_self hε)
  obtain ⟨s,hs,hsub⟩ := Metric.isOpen_iff.mp (hK.image hP.continuous).isClosed.isOpen_compl x hnot
  refine ⟨min 1 (s/2),lt_min zero_lt_one (by linarith),fun y hy ζ hζ => ?_⟩
  have hy1 : ‖y-x‖ ≤ 1 := hy.trans (min_le_left _ _)
  have hyS : y ∈ Metric.ball x s := by
    rw [Metric.mem_ball,dist_eq_norm]
    exact (hy.trans (min_le_right _ _)).trans_lt (by linarith)
  have hζ1 := supportSlopes_subset_ball hφ _ hζ
  have hζB : ‖ζ‖ ≤ 1 := by simpa [Metric.mem_closedBall,dist_eq_norm] using hζ1
  have hB : ‖y+ζ‖ ≤ ‖x‖+2 := by
    have h := norm_sub_le y x
    have h' : ‖y‖ ≤ ‖y-x‖+‖x‖ := by
      simpa [sub_add_cancel] using norm_add_le (y-x) x
    exact (norm_add_le y ζ).trans (by linarith)
  have hPy : y = P (y+ζ) := (hprox (y+ζ)).2 y (by simpa [add_sub_cancel_left] using hζ)
  by_contra! hh
  have hyζ : y+ζ ∈ K :=
    ⟨by simpa [Metric.mem_closedBall,dist_eq_norm] using hB,
      by simpa [Metric.mem_ball,dist_eq_norm] using not_lt_of_ge hh⟩
  exact hsub hyS ⟨y+ζ,hyζ,hPy.symm⟩


/-- Inverting the derivative of the proximal map gives uniform first-order
control of every supporting slope. The error estimate uses the norm of the
inverse twice, once for the lifted increment and once for the remainder. -/
theorem proximal_inverse_expansion {d : ℕ} {φ : Space d → ℝ} (hφ : ConvexLip φ)
    {P : Space d → Space d} (hP : LipschitzWith 1 P)
    (hprox : ∀ y, y - P y ∈ supportSlopes φ (P y) ∧
      ∀ x, y-x ∈ supportSlopes φ x → x = P y)
    {x ξ : Space d} (hξ : supportSlopes φ x = {ξ})
    {J Ji : Space d →L[ℝ] Space d} (hJ : HasFDerivAt P J (x+ξ))
    (hinv : ∀ w, Ji (J w) = w) :
    ∀ ε > 0, ∃ r > 0, ∀ y, ‖y-x‖ ≤ r →
      ∀ ζ ∈ supportSlopes φ y, ‖ζ-ξ-(Ji-ContinuousLinearMap.id ℝ (Space d)) (y-x)‖ ≤ ε*‖y-x‖ := by
  intro ε hε
  let M := max 1 ‖Ji‖
  let c := min (1/(2*M)) (ε/(2*M^2))
  have h1M : 1 ≤ M := le_max_left _ _
  have hM : 0 < M := by linarith
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hc1 : 2*M*c ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (show 0 < 2*M by positivity)).mp (min_le_left _ _)
  have hcε : 2*M^2*c ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ (show 0 < 2*M^2 by positivity)).mp (min_le_right _ _)
  have hfd := Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hJ) hc
  obtain ⟨s,hs,hsub⟩ := Metric.mem_nhds_iff.mp hfd
  obtain ⟨r,hr,hlift⟩ := proximal_lift_local hφ hP hprox hξ hs
  refine ⟨r,hr,fun y hy ζ hζ => ?_⟩
  let a := y-x
  let w := (y+ζ)-(x+ξ)
  let R := a - J w
  have hxP : x = P (x+ξ) := (hprox _).2 x (by rw [hξ, add_sub_cancel_left]; exact mem_singleton _)
  have hyP : y = P (y+ζ) := (hprox _).2 y (by simpa [add_sub_cancel_left] using hζ)
  have hws : w ∈ Metric.ball 0 s := by
    simpa [Metric.mem_ball,dist_eq_norm,w] using hlift y hy ζ hζ
  have hR : ‖R‖ ≤ c*‖w‖ := by
    have hh := hsub hws
    have hsum : (x+ξ)+w = y+ζ := by dsimp [w]; abel
    change ‖P ((x+ξ)+w) - P (x+ξ) - J w‖ ≤ c*‖w‖ at hh
    rwa [hsum,← hxP,← hyP] at hh
  have hδ : w = Ji a - Ji R := by
    change w = Ji a - Ji (a - J w)
    simp only [map_sub,hinv]
    abel
  have hop (z : Space d) : ‖Ji z‖ ≤ M * ‖z‖ :=
    (Ji.le_opNorm z).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hδB : ‖w‖ ≤ (2*M)*‖a‖ := by
    have hR' : ‖Ji R‖ ≤ (1/2)*‖w‖ := by
      refine (hop R).trans ((mul_le_mul_of_nonneg_left hR hM.le).trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith only [hc1]) (norm_nonneg _)
    have hh : ‖w‖ ≤ M*‖a‖ + (1/2)*‖w‖ := by
      calc
        _ = ‖Ji a - Ji R‖ := congrArg norm hδ
        _ ≤ ‖Ji a‖ + ‖Ji R‖ := norm_sub_le _ _
        _ ≤ _ := add_le_add (hop a) hR'
    linarith
  have herr : ζ-ξ-(Ji-ContinuousLinearMap.id ℝ (Space d)) a = -Ji R := by
    have hwa : ζ-ξ = w-a := by dsimp [w,a]; abel
    rw [hwa,hδ]
    change Ji a - Ji R - a - (Ji a - a) = _
    abel
  rw [herr,norm_neg]
  calc
    _ ≤ M*‖R‖ := hop R
    _ ≤ M*(c*‖w‖) := mul_le_mul_of_nonneg_left hR hM.le
    _ ≤ M*(c*((2*M)*‖a‖)) := by gcongr
    _ = (2*M^2*c)*‖a‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcε (norm_nonneg _)


private theorem slope_linear_nonneg {d : ℕ} {φ : Space d → ℝ} (hφ : ConvexLip φ)
    {x ξ : Space d} (hξ : ξ ∈ supportSlopes φ x) {L : Space d →L[ℝ] Space d}
    (h : ∀ ε > 0, ∃ r > 0, ∀ y, ‖y-x‖ ≤ r →
      ∀ ζ ∈ supportSlopes φ y, ‖ζ-ξ-L (y-x)‖ ≤ ε*‖y-x‖) (v : Space d) :
    0 ≤ inner ℝ (L v) v := by
  by_contra! hn
  let ε := -inner ℝ (L v) v / (2*(‖v‖^2 + 1))
  have hε : 0 < ε := div_pos (neg_pos.mpr hn) (by positivity)
  obtain ⟨r,hr,hh⟩ := h ε hε
  let t := r/(‖v‖+1)
  have ht : 0 < t := div_pos hr (by positivity)
  let y := x+t • v
  have hy : y-x = t • v := by dsimp [y]; abel
  have hyn : ‖y-x‖ = t*‖v‖ := by rw [hy,norm_smul,Real.norm_of_nonneg ht.le]
  have hyr : ‖y-x‖ ≤ r := by
    rw [hyn]; dsimp only [t]; rw [div_mul_eq_mul_div,div_le_iff₀ (show 0 < ‖v‖+1 by positivity)]
    nlinarith only [hr]
  obtain ⟨ζ,hζ⟩ := (supportSlopes_compact hφ y).1
  have hmo : 0 ≤ inner ℝ (ζ-ξ) (y-x) := by
    have h1 := hξ y
    have h2 := hζ x
    rw [← neg_sub y x, inner_neg_right] at h2
    rw [inner_sub_left]
    linarith
  have hrem := hh y hyr ζ hζ
  let e := ζ-ξ-L (y-x)
  have hb : inner ℝ e (y-x) ≤ ε*‖y-x‖^2 := by
    refine (real_inner_le_norm _ _).trans ?_
    exact (mul_le_mul_of_nonneg_right hrem (norm_nonneg _)).trans_eq (by ring)
  have hmo' : 0 ≤ inner ℝ e (y-x) + inner ℝ (L (y-x)) (y-x) := by
    rw [← inner_add_left, show e + L (y-x) = ζ-ξ by dsimp [e]; abel]
    exact hmo
  have hbad : 0 ≤ (t^2) * (ε*‖v‖^2 + inner ℝ (L v) v) := by
    rw [hyn] at hb
    rw [hy, map_smul, real_inner_smul_left, real_inner_smul_right] at hmo'
    rw [hy] at hb
    simp only [real_inner_smul_right] at hb hmo'
    nlinarith only [hmo',hb]
  have hpos : 0 ≤ ε*‖v‖^2 + inner ℝ (L v) v :=
    nonneg_of_mul_nonneg_right hbad (sq_pos_of_pos ht)
  have hh' : ε * (2*(‖v‖^2+1)) = -inner ℝ (L v) v :=
    div_mul_cancel₀ _ (by positivity)
  nlinarith only [hpos,hh',hε,hn]

/-- The first-order part of the desired almost-everywhere subgradient
expansion, with a self-adjoint nonnegative linear map. -/
theorem subgradient_ae_first_order {d : ℕ} (φ : Space d → ℝ) (hφ : ConvexLip φ) :
    ∀ᵐ x ∂(volume : Measure (Space d)),
      ∃ ξ : Space d, ∃ L : Space d →L[ℝ] Space d,
        supportSlopes φ x = {ξ} ∧ SelfAdjointNonneg L ∧
        ∀ ε > 0, ∃ r > 0, ∀ y, ‖y-x‖ ≤ r →
          ∀ ζ ∈ supportSlopes φ y, ‖ζ-ξ-L (y-x)‖ ≤ ε * ‖y-x‖ := by
  obtain ⟨P,hP,hprox⟩ := prox_exists φ hφ
  filter_upwards [proximal_regular_ae φ hφ P hP hprox] with x hx
  obtain ⟨ξ,hξ,hd,hdet⟩ := hx
  let J := fderiv ℝ P (x+ξ)
  let e := J.toLinearMap.equivOfDetNeZero hdet
  let Ji : Space d →L[ℝ] Space d := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let L := Ji-ContinuousLinearMap.id ℝ (Space d)
  have hJe (w : Space d) : J w = e w := rfl
  have hleft (w : Space d) : Ji (J w) = w := by rw [hJe]; exact e.symm_apply_apply w
  have hright (w : Space d) : J (Ji w) = w := by rw [hJe]; exact e.apply_symm_apply w
  have he := proximal_inverse_expansion hφ hP hprox hξ hd.hasFDerivAt hleft
  have hJs : ∀ v w, inner ℝ (J v) w = inner ℝ v (J w) :=
    prox_fderiv_symmetric hP (fun y => (hprox y).1) hd
  have hLs (v w : Space d) : inner ℝ (L v) w = inner ℝ v (L w) := by
    have h := hJs (Ji v) (Ji w)
    rw [hright,hright] at h
    change inner ℝ (Ji v-v) w = inner ℝ v (Ji w-w)
    simpa only [inner_sub_left,inner_sub_right] using congrArg (fun r : ℝ => r - inner ℝ v w) h.symm
  have hmem : ξ ∈ supportSlopes φ x := by rw [hξ]; exact mem_singleton _
  exact ⟨ξ,L,hξ,⟨hLs,slope_linear_nonneg hφ hmem he⟩,he⟩
end RepulsiveChaos.ConvexProof
