module

public import RieszChaos.ProofsB.S5.Sharp.SharpInitialVariation
public import RieszChaos.ProofsB.S5.Sharp.FieldTimeLipschitz

/-!
# Time-sharpened defect estimate

Using the uniform time-Lipschitz continuity of the Riesz field from
`FieldTimeLipschitz`, the additive constant in the sharp defect bound is
removed: the whole time-translation defect is `O(u (1 + |v_k|))`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos.ProofsB.S10

open RieszChaos

/-- Position displacement of the independent path is `O(u |v| + u^2 CE)`. -/
lemma norm_position_independentPath_sub_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (z : Phase)
    {CE : ℝ} (hCE0 : 0 ≤ CE)
    (hCE : ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖rieszField α f t (position z)‖ ≤ CE) :
    ‖position (independentPath Φ s u z) - position z‖ ≤
      u * ‖velocity z‖ + u ^ 2 * CE := by
  have hEcont : ContinuousOn
      (fun r : ℝ => rieszField α f (s + r) (position (independentPath Φ s r z)))
      (Set.Icc (0 : ℝ) u) :=
    continuousOn_rieszField_independent_Icc hα hf hΦ hs hT hu1 z
  have hpos := independentPath_position_eq_integral hΦ hs hT hu0 hu1 z
  have hpos' : position (independentPath Φ s u z) =
      position z + ∫ r in (0 : ℝ)..u,
        velocity (independentPath Φ s r z) := hpos
  rw [hpos', add_sub_cancel_left]
  have hint_bound : ‖∫ r in (0 : ℝ)..u,
        velocity (independentPath Φ s r z)‖ ≤ u * (‖velocity z‖ + u * CE) := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := u) (C := ‖velocity z‖ + u * CE)
      (f := fun r : ℝ => velocity (independentPath Φ s r z))
      (fun r hr => by
        rw [Set.uIoc_of_le hu0] at hr
        have hr0 : 0 ≤ r := hr.1.le
        have hru : r ≤ u := hr.2
        have hEcontr : ContinuousOn
            (fun q : ℝ => rieszField α f (s + q)
              (position (independentPath Φ s q z))) (Set.Icc (0 : ℝ) r) :=
          hEcont.mono (fun q hq => ⟨hq.1, le_trans hq.2 hru⟩)
        have hvelr := independentPath_velocity_eq_integral hΦ hs hT hr0
          (le_trans hru hu1) z hEcontr
        have hfield_int : ‖∫ q in (0 : ℝ)..r,
              rieszField α f (s + q) (position (independentPath Φ s q z))‖ ≤
            u * CE := by
          have hle2 := intervalIntegral.norm_integral_le_of_norm_le_const
            (a := (0 : ℝ)) (b := r) (C := CE)
            (f := fun q : ℝ => rieszField α f (s + q)
              (position (independentPath Φ s q z)))
            (fun x hx => by
              rw [Set.uIoc_of_le hr0] at hx
              have hxIcc : x ∈ Set.Icc (0 : ℝ) u :=
                ⟨hx.1.le, le_trans hx.2 hru⟩
              have hmem : s + x ∈ profileTimeInterval T := by
                unfold profileTimeInterval
                constructor <;> linarith [hs.1, hs.2, hxIcc.1, hxIcc.2, hu1]
              exact hCE (s + x) hmem (independentPath Φ s x z))
          rw [sub_zero, abs_of_nonneg hr0] at hle2
          have hCEu : CE * r ≤ CE * u := mul_le_mul_of_nonneg_left hru hCE0
          linarith
        rw [hvelr]
        have htri := norm_add_le (velocity z)
          (∫ q in (0 : ℝ)..r,
            rieszField α f (s + q) (position (independentPath Φ s q z)))
        linarith)
    rw [sub_zero, abs_of_nonneg hu0] at hle
    simpa [mul_comm] using hle
  have hle2 := hint_bound
  nlinarith [hle2]

/-- Position Lipschitz continuity of the Riesz field, extracted from
`UniformBoundedLipschitzField`. -/
lemma field_position_lipschitz {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : StrongProfile α T f) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ profileTimeInterval T, ∀ x y : Pos,
      ‖rieszField α f t x - rieszField α f t y‖ ≤ L * ‖x - y‖ := by
  obtain ⟨L, hL0, hL⟩ := hf.toBaseProfile.field_boundedLipschitz.lipschitz
  refine ⟨L, hL0, fun t ht x y => ?_⟩
  have h := hL t ht ((x, (0 : Pos)) : Phase) ((y, (0 : Pos)) : Phase)
  have hpdist : phaseDist ((x, (0 : Pos)) : Phase) ((y, (0 : Pos)) : Phase) =
      ‖x - y‖ := by
    unfold phaseDist phaseNorm phaseNormSq
    have hsub : (((x, (0 : Pos)) : Phase) - ((y, (0 : Pos)) : Phase)) =
        (x - y, (0 : Pos)) := by
      ext <;> simp
    rw [hsub]
    simp
  have hpos1 : position ((x, (0 : Pos)) : Phase) = x := rfl
  have hpos2 : position ((y, (0 : Pos)) : Phase) = y := rfl
  simpa [hpos1, hpos2, hpdist] using h

/-- Uniform-in-`N,Z,k,u` time-translation defect bound with no additive
constant: `variationSize(defect) ≤ C u (1 + |v_k|)`. -/
lemma variationSize_defect_le_sharp_time
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N : ℕ) (Z : Config N) (k : Fin N) (u : ℝ),
        0 ≤ u → u ≤ 1 →
        variationSize (independentTimeTranslationDefect α f Φ N s u Z k) u ≤
          C * u * (1 + ‖velocity (Z k)‖) := by
  obtain ⟨CE, hCE0, hCE⟩ := hf.toBaseProfile.field_boundedLipschitz.bounded
  obtain ⟨Lt, hLt0, hLt⟩ :=
    rieszField_time_lipschitz hα hf.toBaseProfile.toC2
  obtain ⟨Lx, hLx0, hLx⟩ := field_position_lipschitz hf
  let K : ℝ := vlasovFieldLipConst (α := α) (T := T) (f := f) hf.toBaseProfile
  have hK1 : 1 ≤ K :=
    vlasovFieldLipConst_one_le (α := α) (T := T) (f := f) hf.toBaseProfile
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  let C0 : ℝ := K * Real.exp (1 + K)
  have hC0 : 0 ≤ C0 := mul_nonneg hKpos.le (Real.exp_pos _).le
  let C : ℝ := 4 * (C0 + Lt + Lx) * (1 + CE)
  have hCnonneg : 0 ≤ C := by
    dsimp [C]
    have hsum : 0 ≤ C0 + Lt + Lx := by linarith
    positivity
  refine ⟨C, hCnonneg, fun N Z k u hu0 hu1 => ?_⟩
  have hsP : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  let z : Phase := Z k
  let E0 : Pos := rieszField α f s (position z)
  have hE0 : ‖E0‖ ≤ CE := hCE s hsP z
  let w0 : Phase := (velocity z, E0)
  let free0 : Phase := (position w0 + u • velocity w0, velocity w0)
  let L : Phase →L[ℝ] Phase :=
    fderiv ℝ (fun w : Phase => independentPath Φ s u w) z
  have hsharp :=
    RieszChaos.S5Perturb.norm_fderiv_independentPath_sub_freeFlow_le_sharp
      (α := α) (T := T) (f := f) (Φ := Φ) hf.toBaseProfile hΦ hs hT
      ⟨hu0, hu1⟩ z w0
  have hsharp_pos :
      ‖position (L w0 - free0)‖ ≤
        C0 * (u ^ 2 * ‖velocity (Z k)‖ + u ^ 3 * CE) := by
    have h := hsharp.1
    have h' : ‖position ((fderiv ℝ (fun w : Phase => independentPath Φ s u w) z) w0 -
        (position w0 + u • velocity w0, velocity w0))‖ ≤
        C0 * (u ^ 2 * ‖position w0‖ + u ^ 3 * ‖velocity w0‖) := by
      simpa [C0, K] using h
    have hpos : position w0 = velocity (Z k) := rfl
    have hvel : ‖velocity w0‖ = ‖E0‖ := rfl
    have hE0' : ‖velocity w0‖ ≤ CE := by rw [hvel]; exact hE0
    have hstep : u ^ 3 * ‖velocity w0‖ ≤ u ^ 3 * CE :=
      mul_le_mul_of_nonneg_left hE0' (pow_nonneg hu0 3)
    have hsum : u ^ 2 * ‖position w0‖ + u ^ 3 * ‖velocity w0‖ ≤
        u ^ 2 * ‖velocity (Z k)‖ + u ^ 3 * CE := by
      rw [hpos]
      linarith
    exact h'.trans (mul_le_mul_of_nonneg_left hsum hC0)
  have hsharp_vel :
      ‖velocity (L w0 - free0)‖ ≤
        C0 * (u * ‖velocity (Z k)‖ + u ^ 2 * CE) := by
    have h := hsharp.2
    have h' : ‖velocity ((fderiv ℝ (fun w : Phase => independentPath Φ s u w) z) w0 -
        (position w0 + u • velocity w0, velocity w0))‖ ≤
        C0 * (u * ‖position w0‖ + u ^ 2 * ‖velocity w0‖) := by
      simpa [C0, K] using h
    have hpos : position w0 = velocity (Z k) := rfl
    have hE0' : ‖velocity w0‖ ≤ CE := hE0
    have hstep : u ^ 2 * ‖velocity w0‖ ≤ u ^ 2 * CE :=
      mul_le_mul_of_nonneg_left hE0' (pow_nonneg hu0 2)
    have hsum : u * ‖position w0‖ + u ^ 2 * ‖velocity w0‖ ≤
        u * ‖velocity (Z k)‖ + u ^ 2 * CE := by
      rw [hpos]
      linarith
    exact h'.trans (mul_le_mul_of_nonneg_left hsum hC0)
  have hfirst : variationSize (L w0 - free0) u ≤
      2 * C0 * u * ‖velocity (Z k)‖ + 2 * C0 * u ^ 2 * CE := by
    by_cases hu : u = 0
    · subst hu
      have hvel0 : ‖velocity (L w0 - free0)‖ ≤ 0 := by
        have := hsharp_vel
        simpa using this
      have hvzero : velocity (L w0 - free0) = 0 :=
        norm_eq_zero.mp (le_antisymm hvel0 (norm_nonneg _))
      simp [variationSize, hvzero]
    · have hupos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu)
      have hposdiv : ‖position (L w0 - free0)‖ / u ≤
          C0 * (u * ‖velocity (Z k)‖ + u ^ 2 * CE) := by
        calc ‖position (L w0 - free0)‖ / u
            ≤ (C0 * (u ^ 2 * ‖velocity (Z k)‖ + u ^ 3 * CE)) / u :=
              div_le_div_of_nonneg_right hsharp_pos hupos.le
          _ = C0 * (u * ‖velocity (Z k)‖ + u ^ 2 * CE) := by
              field_simp [hu]
      unfold variationSize
      linarith
  let φ : Phase := independentPath Φ s u z
  have hmem_su : s + u ∈ profileTimeInterval T := by
    unfold profileTimeInterval
    constructor <;> linarith [hs.1, hs.2, hu0, hu1]
  have hEcont : ContinuousOn
      (fun r : ℝ => rieszField α f (s + r) (position (independentPath Φ s r z)))
      (Set.Icc (0 : ℝ) u) :=
    continuousOn_rieszField_independent_Icc hα hf hΦ hs hT hu1 z
  have hvelint : velocity φ =
      velocity z + ∫ r in (0 : ℝ)..u,
        rieszField α f (s + r) (position (independentPath Φ s r z)) := by
    simpa [φ] using
      independentPath_velocity_eq_integral hΦ hs hT hu0 hu1 z hEcont
  let B : ℝ := Lt * u + Lx * (u * ‖velocity (Z k)‖ + u ^ 2 * CE)
  have hB_nonneg : 0 ≤ B := by
    dsimp [B]
    have hV : 0 ≤ ‖velocity (Z k)‖ := norm_nonneg _
    positivity
  have hEdiff_point : ∀ r ∈ Set.Icc (0 : ℝ) u,
      ‖E0 - rieszField α f (s + r)
        (position (independentPath Φ s r z))‖ ≤ B := by
    intro r hr
    have hr0 : 0 ≤ r := hr.1
    have hru : r ≤ u := hr.2
    have hmem_sr : s + r ∈ profileTimeInterval T := by
      unfold profileTimeInterval
      constructor <;> linarith [hs.1, hs.2, hr0, hru, hu1]
    have htime := hLt s hsP (s + r) hmem_sr (position z)
    have htime' : ‖rieszField α f (s + r) (position z) - E0‖ ≤ Lt * r := by
      have hsub : (s + r) - s = r := by ring
      rw [hsub] at htime
      have habs : |r| = r := abs_of_nonneg hr0
      simpa [E0, habs] using htime
    have hspace := hLx (s + r) hmem_sr (position z)
      (position (independentPath Φ s r z))
    have hposdiff := norm_position_independentPath_sub_le
      (α := α) (T := T) (f := f) (Φ := Φ) hα hf hΦ hs hT hr0
      (le_trans hru hu1) z hCE0 hCE
    have hspace' : ‖rieszField α f (s + r) (position z) -
        rieszField α f (s + r) (position (independentPath Φ s r z))‖ ≤
        Lx * (r * ‖velocity (Z k)‖ + r ^ 2 * CE) := by
      calc ‖rieszField α f (s + r) (position z) -
            rieszField α f (s + r) (position (independentPath Φ s r z))‖
          ≤ Lx * ‖position z - position (independentPath Φ s r z)‖ := hspace
        _ = Lx * ‖position (independentPath Φ s r z) - position z‖ := by
            rw [norm_sub_rev]
        _ ≤ Lx * (r * ‖velocity (Z k)‖ + r ^ 2 * CE) :=
            mul_le_mul_of_nonneg_left hposdiff hLx0
    -- direct triangle inequality
    have htri : ‖E0 - rieszField α f (s + r)
          (position (independentPath Φ s r z))‖ ≤
        ‖E0 - rieszField α f (s + r) (position z)‖ +
          ‖rieszField α f (s + r) (position z) -
            rieszField α f (s + r)
              (position (independentPath Φ s r z))‖ := by
      have h := norm_add_le (E0 - rieszField α f (s + r) (position z))
        (rieszField α f (s + r) (position z) -
          rieszField α f (s + r) (position (independentPath Φ s r z)))
      have heq : E0 - rieszField α f (s + r)
            (position (independentPath Φ s r z)) =
          (E0 - rieszField α f (s + r) (position z)) +
            (rieszField α f (s + r) (position z) -
              rieszField α f (s + r)
                (position (independentPath Φ s r z))) := by abel
      rwa [heq]
    have h1 : ‖E0 - rieszField α f (s + r) (position z)‖ ≤ Lt * r := by
      rw [norm_sub_rev]
      exact htime'
    have h2 : r * ‖velocity (Z k)‖ ≤ u * ‖velocity (Z k)‖ :=
      mul_le_mul_of_nonneg_right hru (norm_nonneg _)
    have h3 : r ^ 2 * CE ≤ u ^ 2 * CE := by
      have hr2 : r ^ 2 ≤ u ^ 2 := by nlinarith [hr0, hru]
      exact mul_le_mul_of_nonneg_right hr2 hCE0
    have hLtr : Lt * r ≤ Lt * u := mul_le_mul_of_nonneg_left hru hLt0
    have hsum : Lt * r + Lx * (r * ‖velocity (Z k)‖ + r ^ 2 * CE) ≤
        Lt * u + Lx * (u * ‖velocity (Z k)‖ + u ^ 2 * CE) := by
      have hinner : r * ‖velocity (Z k)‖ + r ^ 2 * CE ≤
          u * ‖velocity (Z k)‖ + u ^ 2 * CE := add_le_add h2 h3
      have := mul_le_mul_of_nonneg_left hinner hLx0
      linarith
    exact htri.trans (by linarith [h1, hspace', hsum])
  have hsecond : variationSize
      (free0 - vlasovField α f (s + u) (independentPath Φ s u z)) u ≤ 2 * B := by
    have hfree_pos : position
        (free0 - vlasovField α f (s + u) φ) =
        u • E0 - ∫ r in (0 : ℝ)..u,
          rieszField α f (s + r) (position (independentPath Φ s r z)) := by
      have hfree_pos' : position free0 = velocity z + u • E0 := rfl
      have hvf_pos : position (vlasovField α f (s + u) φ) = velocity φ := rfl
      rw [show position (free0 - vlasovField α f (s + u) φ) =
          position free0 - position (vlasovField α f (s + u) φ) from rfl]
      rw [hfree_pos', hvf_pos, hvelint]
      abel
    have hvel_eq : velocity
        (free0 - vlasovField α f (s + u) (independentPath Φ s u z)) =
        E0 - rieszField α f (s + u) (position (independentPath Φ s u z)) := by
      have hfree_vel : velocity free0 = E0 := rfl
      have hvf_vel : velocity (vlasovField α f (s + u) φ) =
          rieszField α f (s + u) (position φ) := rfl
      rw [show velocity (free0 - vlasovField α f (s + u) φ) =
          velocity free0 - velocity (vlasovField α f (s + u) φ) from rfl]
      rw [hfree_vel, hvf_vel]
    have hpos_norm : ‖position
        (free0 - vlasovField α f (s + u) (independentPath Φ s u z))‖ ≤ u * B := by
      rw [hfree_pos]
      have hEqInt : u • E0 - ∫ r in (0 : ℝ)..u,
          rieszField α f (s + r) (position (independentPath Φ s r z)) =
          ∫ r in (0 : ℝ)..u, (E0 - rieszField α f (s + r)
            (position (independentPath Φ s r z))) := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const
          (hEcont.intervalIntegrable_of_Icc hu0)]
        rw [intervalIntegral.integral_const]
        simp
      rw [hEqInt]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := u) (C := B)
        (f := fun r : ℝ => E0 - rieszField α f (s + r)
          (position (independentPath Φ s r z)))
        (fun r hr => by
          rw [Set.uIoc_of_le hu0] at hr
          exact hEdiff_point r ⟨hr.1.le, hr.2⟩)
      rw [sub_zero, abs_of_nonneg hu0] at hle
      simpa [mul_comm] using hle
    have hvel_norm : ‖velocity
        (free0 - vlasovField α f (s + u) (independentPath Φ s u z))‖ ≤ B := by
      rw [hvel_eq]
      exact hEdiff_point u ⟨hu0, le_rfl⟩
    have hposdiv : ‖position
        (free0 - vlasovField α f (s + u) (independentPath Φ s u z))‖ / u ≤ B := by
      by_cases hu : u = 0
      · subst hu
        have hpos0 : ‖position
            (free0 - vlasovField α f (s + 0)
              (independentPath Φ s 0 z))‖ = 0 := by
          have := hpos_norm
          simpa using this
        simp [hB_nonneg]
      · have hupos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu)
        calc ‖position (free0 - vlasovField α f (s + u)
              (independentPath Φ s u z))‖ / u
            ≤ (u * B) / u := div_le_div_of_nonneg_right hpos_norm hupos.le
          _ = B := by field_simp [hu]
    unfold variationSize
    linarith
  have hdef_eq : independentTimeTranslationDefect α f Φ N s u Z k =
      (L w0 - free0) +
        (free0 - vlasovField α f (s + u) (independentPath Φ s u z)) := by
    unfold independentTimeTranslationDefect
    dsimp only [L, w0, free0, E0, z]
    rw [sub_add_sub_cancel]
    rfl
  rw [hdef_eq]
  have hadd := variationSize_add_le (L w0 - free0)
    (free0 - vlasovField α f (s + u) (independentPath Φ s u z)) hu0
  have hu2le : u ^ 2 ≤ u := by nlinarith [hu0, hu1]
  have hfirst' : variationSize (L w0 - free0) u ≤
      2 * C0 * u * (1 + ‖velocity (Z k)‖) * (1 + CE) := by
    have hV : 0 ≤ ‖velocity (Z k)‖ := norm_nonneg _
    have h1 : u ^ 2 * CE ≤ u * CE := mul_le_mul_of_nonneg_right hu2le hCE0
    have h2 : ‖velocity (Z k)‖ + CE ≤
        (1 + ‖velocity (Z k)‖) * (1 + CE) := by nlinarith [hV, hCE0]
    have hfirst'' : 2 * C0 * u * ‖velocity (Z k)‖ + 2 * C0 * u ^ 2 * CE ≤
        2 * C0 * u * (‖velocity (Z k)‖ + CE) := by
      nlinarith [mul_nonneg hC0 hCE0, h1]
    calc variationSize (L w0 - free0) u
        ≤ 2 * C0 * u * ‖velocity (Z k)‖ + 2 * C0 * u ^ 2 * CE := hfirst
      _ ≤ 2 * C0 * u * (‖velocity (Z k)‖ + CE) := hfirst''
      _ ≤ 2 * C0 * u * ((1 + ‖velocity (Z k)‖) * (1 + CE)) := by
          have hcoef : 0 ≤ 2 * C0 * u := by positivity
          exact mul_le_mul_of_nonneg_left h2 hcoef
      _ = 2 * C0 * u * (1 + ‖velocity (Z k)‖) * (1 + CE) := by ring
  have hB_bound : B ≤ u * (Lt + Lx) * (1 + ‖velocity (Z k)‖) * (1 + CE) := by
    have hV : 0 ≤ ‖velocity (Z k)‖ := norm_nonneg _
    have h1 : u ^ 2 * CE ≤ u * CE := mul_le_mul_of_nonneg_right hu2le hCE0
    have hB' : B ≤ u * (Lt + Lx * ‖velocity (Z k)‖ + Lx * CE) := by
      dsimp [B]
      have hcoef : 0 ≤ Lx := hLx0
      have hinner : u * ‖velocity (Z k)‖ + u ^ 2 * CE ≤
          u * (‖velocity (Z k)‖ + CE) := by
        nlinarith
      have := mul_le_mul_of_nonneg_left hinner hLx0
      have hLt : Lt * u = u * Lt := by ring
      rw [hLt]
      nlinarith
    have hterm : Lt + Lx * ‖velocity (Z k)‖ + Lx * CE ≤
        (Lt + Lx) * (1 + ‖velocity (Z k)‖) * (1 + CE) := by
      have hpos1 : 0 ≤ Lt + Lx := by linarith
      have hpos2 : 0 ≤ 1 + ‖velocity (Z k)‖ := by positivity
      have hpos3 : 0 ≤ 1 + CE := by positivity
      have hV' : Lx * ‖velocity (Z k)‖ ≤ (Lt + Lx) * ‖velocity (Z k)‖ :=
        mul_le_mul_of_nonneg_right (by linarith) hV
      have hCE' : Lx * CE ≤ (Lt + Lx) * CE :=
        mul_le_mul_of_nonneg_right (by linarith) hCE0
      have hLT : Lt ≤ Lt + Lx := by linarith
      have hmul : (Lt + Lx) * (1 + ‖velocity (Z k)‖) * (1 + CE) =
          (Lt + Lx) + (Lt + Lx) * ‖velocity (Z k)‖ +
            (Lt + Lx) * CE + (Lt + Lx) * ‖velocity (Z k)‖ * CE := by ring
      nlinarith [mul_nonneg hpos1 (mul_nonneg hV hCE0)]
    calc B ≤ u * (Lt + Lx * ‖velocity (Z k)‖ + Lx * CE) := hB'
      _ ≤ u * ((Lt + Lx) * (1 + ‖velocity (Z k)‖) * (1 + CE)) := by
          exact mul_le_mul_of_nonneg_left hterm hu0
      _ = u * (Lt + Lx) * (1 + ‖velocity (Z k)‖) * (1 + CE) := by ring
  have hsecond' : variationSize
      (free0 - vlasovField α f (s + u) (independentPath Φ s u z)) u ≤
      2 * u * (Lt + Lx) * (1 + ‖velocity (Z k)‖) * (1 + CE) := by
    have := hsecond
    have hB2 := mul_le_mul_of_nonneg_left hB_bound (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  have hfinal : variationSize
        ((L w0 - free0) +
          (free0 - vlasovField α f (s + u) (independentPath Φ s u z))) u ≤
      4 * (C0 + Lt + Lx) * (1 + CE) * u * (1 + ‖velocity (Z k)‖) := by
    have hadd' := variationSize_add_le (L w0 - free0)
      (free0 - vlasovField α f (s + u) (independentPath Φ s u z)) hu0
    have hsum := add_le_add hfirst' hsecond'
    have hcoef : 2 * C0 * u * (1 + ‖velocity (Z k)‖) * (1 + CE) +
        2 * u * (Lt + Lx) * (1 + ‖velocity (Z k)‖) * (1 + CE) ≤
        4 * (C0 + Lt + Lx) * (1 + CE) * u * (1 + ‖velocity (Z k)‖) := by
      have hV : 0 ≤ 1 + ‖velocity (Z k)‖ := by positivity
      have hCE1 : 0 ≤ 1 + CE := by positivity
      have hL : 0 ≤ Lt + Lx := by linarith
      have hnonneg : 0 ≤ (2 * C0 + 2 * (Lt + Lx)) * (1 + CE) * u *
          (1 + ‖velocity (Z k)‖) := by positivity
      nlinarith [hnonneg]
    calc variationSize ((L w0 - free0) +
          (free0 - vlasovField α f (s + u) (independentPath Φ s u z))) u
        ≤ variationSize (L w0 - free0) u +
            variationSize (free0 - vlasovField α f (s + u)
              (independentPath Φ s u z)) u := hadd'
      _ ≤ 2 * C0 * u * (1 + ‖velocity (Z k)‖) * (1 + CE) +
          2 * u * (Lt + Lx) * (1 + ‖velocity (Z k)‖) * (1 + CE) := hsum
      _ ≤ 4 * (C0 + Lt + Lx) * (1 + CE) * u * (1 + ‖velocity (Z k)‖) := hcoef
  simpa [C] using hfinal

end RieszChaos.ProofsB.S10
