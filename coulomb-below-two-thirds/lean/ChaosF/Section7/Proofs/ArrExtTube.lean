module

public import ChaosF.Section7.Proofs.ArrExtTilt
public import ChaosF.Section7.Proofs.ArrRepeatDefs
public import ChaosF.Section7.Proofs.ArrVisitMean
public import ChaosF.Section3.Proofs.VisitOne
public import ChaosF.Section3.Proofs.SparseCells

/-! # Coarse tube mass for the ordinary and inverse-velocity tilted laws -/

@[expose] public section

namespace ChaosF.Proofs

open Set Finset MeasureTheory S6 S7
open scoped ENNReal

private lemma arr_ext_visit_mesh {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) :
    ∃ G : Finset ℝ, (G.card : ℝ) ≤ (b-a)/δ+2 ∧ (∀ v ∈ G, v ∈ Icc a b) ∧
      ∀ t ∈ Icc a b, ∃ v ∈ G, |t-v| ≤ δ := by
  classical
  let n := ⌈(b-a)/δ⌉₊
  let g (j : ℕ) := min b (a + (j : ℝ)*δ)
  let G := (range (n+1)).image g
  refine ⟨G, ?_, ?_, ?_⟩
  · have hc : G.card ≤ n+1 := card_image_le.trans_eq (card_range _)
    have hc' : (G.card : ℝ) ≤ (n : ℝ)+1 := by exact_mod_cast hc
    have hn : (n : ℝ) < (b-a)/δ+1 := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hab) hδ.le)
    linarith
  · intro v hv
    obtain ⟨j, _, rfl⟩ := mem_image.mp hv
    exact ⟨le_min hab (le_add_of_nonneg_right (by positivity)), min_le_left _ _⟩
  · intro t ht
    obtain ⟨j, hj, hleft, hright⟩ := vp_mesh_index a (b-a) δ t hδ ht.1 (by linarith [ht.2])
    refine ⟨g j, mem_image.mpr ⟨j, mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩, ?_⟩
    have hl : t ≤ g j := le_min ht.2 hleft
    have hr : g j ≤ t+δ := (min_le_right _ _).trans hright
    rw [abs_of_nonpos (sub_nonpos.mpr hl)]
    linarith

private lemma arr_ext_tube_aux {P : Prof} {Bs : ℕ → ℝ} {T pad Cf cf : ℝ}
    {F : Pred} {N : ℕ} {s : ℝ} (h : F.Setup s P Bs T pad Cf cf N)
    (μ : Measure Phase) (B : ℝ) (hB : 0 ≤ B)
    (hm : ∀ t ∈ Icc F.α F.θ, ∀ x : Pos, ∀ r : ℝ, 0 < r →
      μ {w | ‖x-(F.E.φ t s w).1‖ ≤ r} ≤ ENNReal.ofReal (B*logScale N*r^3))
    (x : Phase) (a b : ℝ) :
    μ {y : Phase | ![x,y] ∈ arr_probe_coarse N F s a b
      (fun w : Fin 2 → Phase => ‖(F.E.φ F.α s (w 0) - F.E.φ F.α s (w 1)).2‖ ≤ 8*logScale N^2)} ≤
      ENNReal.ofReal ((21^3*(10+2*Cf)*B)*logScale N^9*scTau N*scRf N^2) := by
  classical
  let ℓ := logScale N
  let τ := scTau N
  let R := scRf N
  let U := (8+2*Cf)*ℓ^2
  let δ := R / U
  have hCf := h.env.data.C_pos
  have hℓ : 1 ≤ ℓ := st_logScale_one h.two
  have hℓ₂ : 1 ≤ ℓ^2 := one_le_pow₀ hℓ
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := h.two; omega)
  have hn₀ := zero_lt_one.trans_le hn
  have hτ : 0 < τ := Real.rpow_pos_of_pos hn₀ _
  have hτ₁ : τ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num [eta])
  have hR : 0 < R := Real.rpow_pos_of_pos hn₀ _
  have hRτ : R ≤ τ := Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
  have hU : 0 < U := by unfold U; positivity
  have hδ : 0 < δ := div_pos hR hU
  obtain ⟨G, hGc, hGm, hGcov⟩ := arr_ext_visit_mesh h.ok.order hδ
  have hcard : (G.card : ℝ)*R ≤ (10+2*Cf)*ℓ^2*τ := by
    have hmult := mul_le_mul_of_nonneg_right hGc hR.le
    have he : ((F.θ-F.α)/δ+2)*R = (F.θ-F.α)*U+2*R := by unfold δ; field_simp <;> ring
    rw [he] at hmult
    have hl : F.θ-F.α ≤ τ := h.ok.length
    have h₁ := mul_le_mul_of_nonneg_right hl hU.le
    have h₂ := mul_le_mul_of_nonneg_right hℓ₂ hτ.le
    unfold U at h₁ hmult
    nlinarith only [hmult, h₁, h₂, hRτ]
  let V (t : ℝ) : Set Phase := {y | ‖(F.E.φ t s x).1-(F.E.φ t s y).1‖ ≤ 21*R}
  have hcov : {y : Phase | ![x,y] ∈ arr_probe_coarse N F s a b
      (fun w : Fin 2 → Phase => ‖(F.E.φ F.α s (w 0) - F.E.φ F.α s (w 1)).2‖ ≤ 8*logScale N^2)}
      ⊆ ⋃ t ∈ G, V t := by
    rintro y ⟨hspeed, _, t, ht, _, _, hhit⟩
    change ‖(F.E.φ F.α s x - F.E.φ F.α s y).2‖ ≤ 8*ℓ^2 at hspeed
    change ‖(F.E.φ t s x).1 - (F.E.φ t s y).1‖ ≤ 20*R at hhit
    obtain ⟨v, hv, htv⟩ := hGcov t ht
    let X (q : ℝ) := (F.E.φ q s x).1 - (F.E.φ q s y).1
    let Y (q : ℝ) := (F.E.φ q s x - F.E.φ q s y).2
    have hY (q : ℝ) (hq : q ∈ Icc F.α F.θ) : ‖Y q‖ ≤ U := by
      have hvel := arr_visit_velocity s P Bs T pad Cf cf h x y q hq
      change ‖Y q - Y F.α‖ ≤ 2*Cf*τ at hvel
      have htri := norm_le_norm_add_norm_sub' (Y q) (Y F.α)
      have hsmall : 2*Cf*τ ≤ 2*Cf*ℓ^2 :=
        mul_le_mul_of_nonneg_left (hτ₁.trans hℓ₂) (by positivity)
      unfold U
      change ‖Y F.α‖ ≤ 8*ℓ^2 at hspeed
      linarith only [hvel, htri, hsmall, hspeed]
    have hwin (q : ℝ) (hq : q ∈ Icc F.α F.θ) : q ∈ paddedWindow F.E.T pad := by
      have hp := h.env.data.pad_pos
      exact ⟨by linarith [h.ok.start,hq.1], by linarith [h.ok.stop,hq.2]⟩
    have hX (q : ℝ) (hq : q ∈ Icc F.α F.θ) : HasDerivWithinAt X (Y q) (Icc F.α F.θ) q :=
      (((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt q
          (h.env.flow.deriv s (hwin s h.mem) q (hwin q hq) x)).sub
        ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt q
          (h.env.flow.deriv s (hwin s h.mem) q (hwin q hq) y))).hasDerivWithinAt
    have hmove := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      hX hY (convex_Icc _ _) (hGm v hv) ht
    rw [Real.norm_eq_abs, norm_sub_rev (X t) (X v)] at hmove
    change ‖X t‖ ≤ 20*R at hhit
    have hd : U*δ = R := by unfold δ; field_simp
    have hdist : ‖X v‖ ≤ 21*R := by
      have hh := (norm_le_norm_add_norm_sub' (X v) (X t)).trans
        (add_le_add hhit (hmove.trans (mul_le_mul_of_nonneg_left htv hU.le)))
      linarith only [hh,hd]
    exact mem_iUnion.mpr ⟨v, mem_iUnion.mpr ⟨hv, hdist⟩⟩
  calc
    _ ≤ μ (⋃ t ∈ G, V t) := measure_mono hcov
    _ ≤ ∑ t ∈ G, μ (V t) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _t ∈ G, ENNReal.ofReal (B*ℓ*(21*R)^3) := Finset.sum_le_sum fun t ht =>
      hm t (hGm t ht) (F.E.φ t s x).1 _ (by positivity)
    _ = ENNReal.ofReal ((G.card : ℝ)*(B*ℓ*(21*R)^3)) := by
      rw [sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = ((G.card : ℝ)*R)*(21^3*B*ℓ*R^2) := by ring
        _ ≤ ((10+2*Cf)*ℓ^2*τ)*(21^3*B*ℓ*R^2) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (21^3*(10+2*Cf)*B)*ℓ^3*τ*R^2 := by ring
        _ ≤ _ := by
          change (21^3*(10+2*Cf)*B)*ℓ^3*τ*R^2 ≤ (21^3*(10+2*Cf)*B)*ℓ^9*τ*R^2
          have hpow : ℓ ^ 3 ≤ ℓ ^ 9 := pow_le_pow_right₀ hℓ (by norm_num)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow (by positivity)) hτ.le) (sq_nonneg _)

theorem arr_ext_tube (P : Prof) (_hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0<C ∧ ∃ n : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (b : Bool), n ≤ N →
      F.Setup (L.I.from' b) P Bs T pad Cf cf N → (∃ A, L.Ok F A) → ∀ (x : Phase) (v : Pos),
        let μ := RepulsiveChaos.markLaw F.E.f (L.I.from' b)
        let S := {y : Phase | ![x,y] ∈ arr_probe_coarse N F (L.I.from' b) L.I.b L.T'
          (arr_rep_speed F L b (n:=0) (8*logScale N^2))}
        μ S ≤ ENNReal.ofReal (C*logScale N^9*scTau N*scRf N^2) ∧
        (μ.withDensity (fun w => ENNReal.ofReal ((scTau N^3+‖v-w.2‖)⁻¹))) S ≤
          ENNReal.ofReal (C*logScale N^9*scTau N*scRf N^2) := by
  by_cases hCf : 0 < Cf
  swap
  · exact ⟨1, one_pos, 0, fun F N L b hn h => (hCf h.env.data.C_pos).elim⟩
  obtain ⟨K, hK, n, htilt⟩ := arr_ext_tilt P Bs T pad Cf cf
  let B := max K (coarseMassK Cf cf)
  have hB : 0 < B := hK.trans_le (le_max_left _ _)
  refine ⟨21^3*(10+2*Cf)*B, by positivity, n, ?_⟩
  intro F N L b hN h _ x v
  let s := L.I.from' b
  let μ := RepulsiveChaos.markLaw F.E.f s
  have hlog : 1 ≤ logScale N := st_logScale_one h.two
  have hμ : μ ≤ ENNReal.ofReal 1 • RepulsiveChaos.markLaw F.E.f s := by simp [μ]
  have hwin (t : ℝ) (ht : t ∈ Icc F.α F.θ) : t ∈ paddedWindow F.E.T pad := by
    have hp := h.env.data.pad_pos
    exact ⟨by linarith [h.ok.start,ht.1], by linarith [h.ok.stop,ht.2]⟩
  refine ⟨arr_ext_tube_aux h μ B hB.le ?_ x L.I.b L.T',
    arr_ext_tube_aux h (μ.withDensity (fun w => ENNReal.ofReal ((scTau N^3+‖v-w.2‖)⁻¹))) B hB.le ?_ x L.I.b L.T'⟩
  · intro t ht y r hr
    have hh := coarse_one_mass h.env.data h.env.flow (hwin s h.mem) (hwin t ht) μ 1 zero_le_one hμ y r hr
    rw [one_mul] at hh
    exact hh.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      ((le_max_right K _).trans (le_mul_of_one_le_right hB.le hlog)) (pow_nonneg hr.le _)))
  · intro t ht y r hr
    refine (htilt F N s hN h t ht y v r hr).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (zero_le_one.trans hlog)) (pow_nonneg hr.le _)

end ChaosF.Proofs
