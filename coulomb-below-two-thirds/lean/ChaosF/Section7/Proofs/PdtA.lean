module

public import ChaosF.Section7.RestartDefs

/-! # Monotonicity of the step list and of the array tests in the constants -/

@[expose] public section

namespace ChaosF.Proofs

open Classical S6 S7 Set MeasureTheory

theorem pdt_pr_nonneg {N : ℕ} (I : Step N) (E : Env) (back : Bool) (z z' : Phase) : 0 ≤ I.pr E back z z' := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨u, _, rfl⟩
  have h : 0 ≤ E.ε N := by
    unfold Env.ε coreRadius; positivity
  exact h.trans (le_max_left _ _)

theorem pdt_pb_nonneg {N : ℕ} (I : Step N) (E : Env) (back : Bool) (z z' : Phase) : 0 ≤ I.pb E back z z' := by
  unfold Step.pb
  refine div_nonneg (by unfold charge; positivity) (mul_nonneg (pdt_pr_nonneg I E back z z') ?_)
  exact (norm_nonneg _).trans (le_max_left _ _)

theorem pdt_list_mono {N : ℕ} {I : Step N} {E : Env} {χ : ℝ → ℝ} {Z : ℝ → Config N} {c Λ Λ' : ℝ} {m₁ : ℕ}
    {S₀ : Finset (Fin N)} (h : StepList I E χ Z c Λ m₁ S₀) (hΛ : Λ ≤ Λ') (hh : 0 ≤ I.h) (hP : 0 ≤ I.P)
    (hd : 0 ≤ I.d) : StepList I E χ Z c Λ' m₁ S₀ := by
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have ha0 : 0 ≤ a0 I.d N := by
    unfold a0 scD likelihoodScale charge; positivity
  have m {x X : ℝ} (hx : x ≤ Λ * X) (hX : 0 ≤ X) : x ≤ Λ' * X := hx.trans (mul_le_mul_of_nonneg_right hΛ hX)
  have hc := h.contact
  refine ⟨⟨⟨hc.list.closed, hc.list.avoid, hc.list.bounded, hc.list.speed, m hc.list.missing hP⟩, hc.error, hc.visit,
    fun u hu x => ⟨(hc.ball u hu x).1.trans hΛ, fun back => ((hc.ball u hu x).2 back).trans hΛ⟩,
    fun u hu x => ⟨(hc.small_ball u hu x).1.trans hΛ, fun back => ((hc.small_ball u hu x).2 back).trans hΛ⟩,
    fun i hi => ?_, m hc.omitted hP⟩, fun back => ?_, fun back => ?_, fun back => ?_,
    fun back i => (h.capped back i).trans hΛ, h.relative, fun back i hi u hu => ?_⟩
  · have hX : 0 ≤ I.h * charge N / I.d ^ 3 := by positivity
    exact ⟨m (hc.rows i hi).1 hX, fun back => m ((hc.rows i hi).2 back) hX⟩
  · have hp := h.prices back
    exact ⟨hp.speed, fun i hi => (hp.degree i hi).trans hΛ, m hp.sum₁ hh, m hp.sum₂ (by positivity),
      hp.max₁, hp.max₂, hp.max₃⟩
  · obtain ⟨s, h1, h2⟩ := h.square back
    exact ⟨s, h1, m h2 hh⟩
  · exact m (h.missplus back) (by positivity)
  · exact m (h.pointwise back i hi u hu) (add_nonneg (mul_nonneg hh (add_nonneg hh ha0))
      (Finset.sum_nonneg fun j _ => pdt_pb_nonneg _ _ _ _ _))

theorem pdt_coarse_mono {F : Pred} {N : ℕ} {s A Λ Λ' : ℝ} {Z : Config N} {S : Finset (Fin N)}
    (h : F.Coarse s Z A Λ S) (hΛ : Λ ≤ Λ') : F.Coarse s Z A Λ' S := by
  have hp : 0 ≤ likelihoodScale N := by unfold likelihoodScale; positivity
  have hj : 0 ≤ N * scTau N * scRho N + likelihoodScale N * jStar N := by
    unfold jStar scTau scRho scRf charge powScale likelihoodScale; positivity
  have m {x X : ℝ} (hx : x ≤ Λ * X) (hX : 0 ≤ X) : x ≤ Λ' * X := hx.trans (mul_le_mul_of_nonneg_right hΛ hX)
  refine ⟨m h.missing hp, h.closed, fun i hi => (h.comp i hi).trans hΛ,
    h.speed, fun i hi => (h.rows i hi).trans hΛ, fun k => (h.cols k).trans hΛ, h.disp,
    m h.sumJ hj, m h.sumB ?_, m h.sumC ?_⟩ <;>
  · simp only [gz, gg, ff, jStar, scTau, scRho, scRf, charge, powScale, likelihoodScale]
    positivity

section Arr
variable {F : Pred} {N : ℕ} {L : Restart N} {χ : ℝ → ℝ} {back : Bool} {Z : Config N}
  {y : Fin N → Fin N → ℝ → Pos} {κ Λ Λ₁ Λ₁' c c' : ℝ} {S₀ S : Finset (Fin N)}

theorem pdt_arr_mono (h : ArrTests F L χ back Z y κ Λ Λ₁ c S₀ S) (hΛ : Λ₁ ≤ Λ₁') (hc : c' ≤ c)
    (hN : 2 ≤ N) (hh : 0 ≤ L.I.h) (hh' : 0 ≤ L.h') (hℓ : 0 ≤ L.ℓ) (hd : 0 ≤ L.I.d) :
    ArrTests F L χ back Z y κ Λ Λ₁' c' S₀ S := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn _
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn _
  have hρ : 0 ≤ scRho N := by unfold scRho powScale; positivity
  have hε : 0 < F.E.ε N := Real.rpow_pos_of_pos hn _
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hp : 0 ≤ likelihoodScale N := by unfold likelihoodScale; positivity
  have hff : 0 ≤ ff N := by unfold ff; positivity
  have hgg : 0 ≤ gg N := by unfold gg; positivity
  have hGG : 0 ≤ GG N := mul_nonneg (by unfold gz; positivity) hgg
  have hf' : 0 ≤ L.f' := by unfold Restart.f'; positivity
  have hsq : 0 ≤ L.sq := Real.sqrt_nonneg _
  have hum : 0 ≤ scum N := by unfold scum scu0 powScale; positivity
  have m {x X : ℝ} (hx : x ≤ Λ₁ * X) (hX : 0 ≤ X) : x ≤ Λ₁' * X := hx.trans (mul_le_mul_of_nonneg_right hΛ hX)
  have ht : tiny L c ≤ tiny L c' :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg hc))
      (mul_nonneg hp hh)
  have hz0 {z : ℝ} (hz : z ∈ Icc (F.E.ε N) (scRho N)) : 0 ≤ z := hε.le.trans hz.1
  obtain ⟨S', hS', hco⟩ := h.coarse
  refine ⟨h.sub, ?_, ?_, ?_, ?_, ?_, ?_, ⟨S', hS', pdt_coarse_mono hco hΛ⟩⟩
  · have hv := h.visits
    refine ⟨hv.speed, fun i hi => (hv.degree i hi).trans hΛ, fun z hz => ?_, fun z hz => ?_, fun z hz x => ?_⟩
    · have := hz0 hz
      exact m (hv.sum z hz) (by positivity)
    · exact m (hv.square z hz) hτ.le
    · exact m (hv.ball z hz x) (by positivity)
  · have hv := h.tubes
    refine ⟨fun w y₁ u t₁ t₂ h1 h2 h3 h4 h5 h6 h7 => ?_, fun z hz w y₁ u t₁ t₂ h1 h2 h3 h4 h5 h6 => ?_,
      fun i hi => (hv.row i hi).trans hΛ, fun k => (hv.col k).trans hΛ,
      fun z hz x y₁ u h1 h2 h3 h4 => ?_⟩
    · have := hR.le.trans h5
      exact m (hv.coarse w y₁ u t₁ t₂ h1 h2 h3 h4 h5 h6 h7)
        (add_nonneg zero_le_one (mul_nonneg (mul_nonneg (by positivity) hff) (le_min zero_le_one (by positivity))))
    · have := hz0 hz
      have hy := hR.le.trans h5
      refine m (hv.weighted z hz w y₁ u t₁ t₂ h1 h2 h3 h4 h5 h6) (add_nonneg (by positivity) ?_)
      split_ifs
      · exact mul_nonneg (by positivity) (le_min zero_le_one (by positivity))
      · positivity
    · have := hz0 hz
      have hy := hR.le.trans h1
      have hmin : 0 ≤ min 1 (u ^ 4) := le_min zero_le_one (by positivity)
      exact m (hv.sparse z hz x y₁ u h1 h2 h3 h4) (by positivity)
  · have hv := h.prop
    refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz sl hsl => ?_⟩
    · exact m (hv.ext z hz) (by positivity)
    · exact m (hv.near z hz) (by positivity)
    · exact m (hv.partner z hz) (by positivity)
    · exact m (hv.repeated z hz) (by positivity)
    · have ha0 : 0 ≤ a0 L.I.d N := by unfold a0 scD likelihoodScale charge; positivity
      refine (hv.mat z hz sl hsl).trans (add_le_add (mul_le_mul_of_nonneg_right hΛ ?_)
        (div_le_div_of_nonneg_right ht hτ.le))
      positivity
  · have hv := h.strong
    exact ⟨fun z hz => (hv.third z hz).trans ht, fun z hz => (hv.partner z hz).trans ht,
      fun z hz => (hv.source z hz).trans ht, fun z hz => m (hv.direct z hz) hh⟩
  · have hv := h.mark
    refine ⟨fun z hz => ?_, fun ho z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
    · exact m (hv.count z hz) (by positivity)
    · have hd2 : 0 ≤ L.I.d ^ 2 := sq_nonneg _
      exact m (hv.slow ho z hz) (by positivity)
    · exact m (hv.edge z hz) (by positivity)
    · exact m (hv.fourth z hz) (by positivity)
    · exact m (hv.third z hz) (by positivity)
    · exact m (hv.partner z hz) (by positivity)
  · have hv := h.mult
    refine ⟨fun z hz => ?_, fun z hz => (hv.strong z hz).trans ht⟩
    exact m (hv.count z hz) (mul_nonneg (mul_nonneg (mul_nonneg hn.le hℓ) hρ) (mul_nonneg hff (by positivity)))

/-- The array tests only depend on the times, the scales and the marker of the restart. -/
theorem pdt_arr_congr {L' : Restart N} (ha : L'.I.a = L.I.a) (hb : L'.I.b = L.I.b) (hh : L'.I.h = L.I.h)
    (hd : L'.I.d = L.I.d) (hT : L'.T' = L.T') (hℓ : L'.ℓ = L.ℓ) (hh' : L'.h' = L.h') (hE : L'.Em = L.Em)
    (h : ArrTests F L χ back Z y κ Λ Λ₁ c S₀ S) : ArrTests F L' χ back Z y κ Λ Λ₁ c S₀ S := by
  obtain ⟨⟨a, b, h₁, d, J, Pa⟩, T₁, ℓ, h₂, Em⟩ := L
  obtain ⟨⟨a', b', h₁', d', J', Pa'⟩, T₁', ℓ', h₂', Em'⟩ := L'
  simp only at ha hb hh hd hT hℓ hh' hE
  subst ha hb hh hd hT hℓ hh' hE
  obtain ⟨hsub, hv, ht, hp, hs, hm, hu, hco⟩ := h
  refine ⟨hsub, ⟨hv.speed, hv.degree, hv.sum, hv.square, hv.ball⟩,
    ⟨ht.coarse, ht.weighted, ht.row, ht.col, ht.sparse⟩,
    ⟨hp.ext, hp.near, hp.partner, hp.repeated, fun z hz sl hsl =>
      hp.mat z hz sl ⟨hsl.nonneg, hsl.square, hsl.edges⟩⟩,
    ⟨hs.third, hs.partner, hs.source, hs.direct⟩,
    ⟨hm.count, hm.slow, hm.edge, hm.fourth, hm.third, hm.partner⟩,
    ⟨hu.count, hu.strong⟩, hco⟩

end Arr

end ChaosF.Proofs
