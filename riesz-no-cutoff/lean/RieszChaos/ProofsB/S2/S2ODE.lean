module

public import RieszChaos.Setting.Linearised
public import RieszChaos.Proofs.SchurOperator
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import RieszChaos.ProofsB.S2.S2Visit

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace

namespace RieszChaos

/-- Relative position of two independent characteristics started at time `s`. -/
noncomputable def s2RelPos (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (zi zk : Phase) (u : ℝ) : Pos :=
  position (Φ (s + u) s zi) - position (Φ (s + u) s zk)

/-- Relative velocity of two independent characteristics started at time `s`. -/
noncomputable def s2RelVel (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (zi zk : Phase) (u : ℝ) : Pos :=
  velocity (Φ (s + u) s zi) - velocity (Φ (s + u) s zk)

lemma s2_rel_hasDerivWithin
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {s h : ℝ} (hh : 0 ≤ h)
    (hs : s ∈ profileTimeInterval T) (hsh : s + h ∈ profileTimeInterval T)
    (zi zk : Phase) :
    (∀ u ∈ Set.Icc (0 : ℝ) h,
      HasDerivWithinAt (fun u : ℝ => s2RelPos Φ s zi zk u)
        (s2RelVel Φ s zi zk u) (Set.Icc 0 h) u) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) h,
      HasDerivWithinAt (fun u : ℝ => s2RelVel Φ s zi zk u)
        (rieszField α f (s + u) (position (Φ (s + u) s zi)) -
          rieszField α f (s + u) (position (Φ (s + u) s zk)))
        (Set.Icc 0 h) u) := by
  have hmem : ∀ u ∈ Set.Icc (0 : ℝ) h, s + u ∈ profileTimeInterval T := by
    intro u hu
    constructor
    · linarith [hs.1, hu.1]
    · linarith [hsh.2, hu.2]
  have hφ : ∀ (z : Phase) (u : ℝ), u ∈ Set.Icc (0 : ℝ) h →
      HasDerivWithinAt (fun r : ℝ => Φ (s + r) s z)
        (vlasovField α f (s + u) (Φ (s + u) s z)) (Set.Icc 0 h) u := by
    intro z u hu
    have hsu := hmem u hu
    have hbase := hframe.characteristics.deriv (s + u) hsu s hs z
    have hid : HasDerivWithinAt (fun r : ℝ => r) (1 : ℝ) (Set.Icc 0 h) u :=
      hasDerivWithinAt_id u (Set.Icc 0 h)
    have hlin : HasDerivWithinAt (fun r : ℝ => s + r) (1 : ℝ) (Set.Icc 0 h) u :=
      hid.const_add s
    have hmap : Set.MapsTo (fun r : ℝ => s + r) (Set.Icc 0 h) (profileTimeInterval T) :=
      fun r hr => hmem r hr
    have hcomp := hbase.scomp u hlin hmap
    simpa [Function.comp_def] using hcomp
  have hpos : ∀ (z : Phase) (u : ℝ), u ∈ Set.Icc (0 : ℝ) h →
      HasDerivWithinAt (fun r : ℝ => position (Φ (s + r) s z))
        (velocity (Φ (s + u) s z)) (Set.Icc 0 h) u := by
    intro z u hu
    have h := (hasFDerivAt_fst (𝕜 := ℝ)).comp_hasDerivWithinAt u (hφ z u hu)
    simpa [Function.comp_def, position, velocity, vlasovField] using h
  have hvel : ∀ (z : Phase) (u : ℝ), u ∈ Set.Icc (0 : ℝ) h →
      HasDerivWithinAt (fun r : ℝ => velocity (Φ (s + r) s z))
        (rieszField α f (s + u) (position (Φ (s + u) s z))) (Set.Icc 0 h) u := by
    intro z u hu
    have h := (hasFDerivAt_snd (𝕜 := ℝ)).comp_hasDerivWithinAt u (hφ z u hu)
    simpa [Function.comp_def, vlasovField, position, velocity] using h
  constructor
  · intro u hu
    have h1 := (hpos zi u hu).sub (hpos zk u hu)
    convert h1 using 1
    · funext r; simp [s2RelPos, Pi.sub_apply]
    · simp [s2RelVel]
  · intro u hu
    have h1 := (hvel zi u hu).sub (hvel zk u hu)
    convert h1 using 1
    funext r; simp [s2RelVel, Pi.sub_apply]

/-- Lipschitz constant of the Vlasov field from a base profile. -/
lemma s2_field_lipschitz {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ profileTimeInterval T, ∀ x y : Pos,
      ‖rieszField α f t x - rieszField α f t y‖ ≤ L * ‖x - y‖ := by
  obtain ⟨L, hL0, hL⟩ := hbase.field_boundedLipschitz.lipschitz
  refine ⟨L, hL0, fun t ht x y => ?_⟩
  have h := hL t ht (x, (0 : Pos)) (y, (0 : Pos))
  have hdist : phaseDist ((x, (0 : Pos)) : Phase) (y, (0 : Pos)) = ‖x - y‖ := by
    unfold phaseDist phaseNorm phaseNormSq
    simp
  simpa [UniformBoundedLipschitzField, position, hdist] using h

/-- In the first case of the deterministic `eq:caps` proof, the relative velocity
stays comparable to its value at the alignment time and the relative position
stays bounded. -/
lemma s2_case1_speed_bounds
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X V A : ℝ → E} {h L : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hL : 0 ≤ L)
    (hLh : L * h ≤ 1 / 8) (hLh2 : L * h ^ 2 ≤ 1 / 8)
    (hX : ∀ u ∈ Set.Icc (0 : ℝ) h, HasDerivWithinAt X (V u) (Set.Icc 0 h) u)
    (hV : ∀ u ∈ Set.Icc (0 : ℝ) h, HasDerivWithinAt V (A u) (Set.Icc 0 h) u)
    (hA : ∀ u ∈ Set.Icc (0 : ℝ) h, ‖A u‖ ≤ L * ‖X u‖)
    {u0 : ℝ} (hu0 : u0 ∈ Set.Icc (0 : ℝ) h)
    (halign : ‖X u0‖ ≤ ‖V u0‖) :
    let W0 := ‖V u0‖
    (∀ u ∈ Set.Icc (0 : ℝ) h, (1 / 2 : ℝ) * W0 ≤ ‖V u‖) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) h, ‖V u‖ ≤ 2 * W0) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) h, ‖X u‖ ≤ 3 * W0) := by
  intro W0
  have hVc : ContinuousOn V (Set.Icc (0 : ℝ) h) :=
    fun u hu => (hV u hu).continuousWithinAt
  have hVb : BddAbove ((fun u => ‖V u‖) '' Set.Icc (0 : ℝ) h) :=
    (isCompact_Icc.image_of_continuousOn hVc.norm).bddAbove
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = sSup ((fun u => ‖V u‖) '' Set.Icc (0 : ℝ) h) := ⟨_, rfl⟩
  have hne : ((fun u => ‖V u‖) '' Set.Icc (0 : ℝ) h).Nonempty :=
    ⟨‖V 0‖, 0, ⟨le_rfl, hh.le⟩, rfl⟩
  have hVM : ∀ u ∈ Set.Icc (0 : ℝ) h, ‖V u‖ ≤ M := fun u hu => by
    rw [hMdef]; exact le_csSup hVb ⟨u, hu, rfl⟩
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hVM 0 ⟨le_rfl, hh.le⟩)
  have hdu : ∀ u ∈ Set.Icc (0 : ℝ) h, ∀ v ∈ Set.Icc (0 : ℝ) h, ‖u - v‖ ≤ h := by
    intro u hu v hv
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
  have hXmv : ∀ u ∈ Set.Icc (0 : ℝ) h, ‖X u - X u0‖ ≤ M * h := by
    intro u hu
    have := (convex_Icc (0 : ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le
      (hX) (fun x hx => hVM x hx) hu0 hu
    calc ‖X u - X u0‖ ≤ M * ‖u - u0‖ := this
      _ ≤ M * h := mul_le_mul_of_nonneg_left (hdu u hu u0 hu0) hM0
  have hXb : ∀ u ∈ Set.Icc (0 : ℝ) h, ‖X u‖ ≤ ‖V u0‖ + h * M := by
    intro u hu
    have h1 := norm_sub_norm_le (X u) (X u0)
    have h2 := hXmv u hu
    have h3 : ‖X u0‖ ≤ ‖V u0‖ := halign
    nlinarith [h1, h2, h3]
  have hAb : ∀ u ∈ Set.Icc (0 : ℝ) h, ‖A u‖ ≤ L * (‖V u0‖ + h * M) := fun u hu =>
    (hA u hu).trans (mul_le_mul_of_nonneg_left (hXb u hu) hL)
  have hVmv : ∀ u ∈ Set.Icc (0 : ℝ) h, ‖V u - V u0‖ ≤ L * (‖V u0‖ + h * M) * h := by
    intro u hu
    have := (convex_Icc (0 : ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le
      (hV) (fun x hx => hAb x hx) hu0 hu
    calc ‖V u - V u0‖ ≤ L * (‖V u0‖ + h * M) * ‖u - u0‖ := this
      _ ≤ L * (‖V u0‖ + h * M) * h :=
        mul_le_mul_of_nonneg_left (hdu u hu u0 hu0)
          (mul_nonneg hL (add_nonneg (norm_nonneg _) (mul_nonneg hh.le hM0)))
  have hkey : L * (‖V u0‖ + h * M) * h ≤ (1 / 8) * ‖V u0‖ + (1 / 8) * M := by
    have e : L * (‖V u0‖ + h * M) * h = (L * h) * ‖V u0‖ + (L * h ^ 2) * M := by ring
    rw [e]
    have h1 : (L * h) * ‖V u0‖ ≤ (1 / 8) * ‖V u0‖ :=
      mul_le_mul_of_nonneg_right hLh (norm_nonneg _)
    have h2 : (L * h ^ 2) * M ≤ (1 / 8) * M :=
      mul_le_mul_of_nonneg_right hLh2 hM0
    linarith
  have hMle' : M ≤ ‖V u0‖ + (1 / 8) * ‖V u0‖ + (1 / 8) * M := by
    rw [hMdef]
    apply csSup_le hne
    rintro _ ⟨v, hv, rfl⟩
    have h1 := hVmv v hv
    have h2 := norm_sub_norm_le (V v) (V u0)
    linarith [h1, h2, hkey]
  have hMle : M ≤ 2 * ‖V u0‖ := by linarith
  have hVle : ∀ u ∈ Set.Icc (0 : ℝ) h, ‖V u‖ ≤ 2 * ‖V u0‖ := fun u hu =>
    (hVM u hu).trans hMle
  have hVlower : ∀ u ∈ Set.Icc (0 : ℝ) h, (1 / 2 : ℝ) * ‖V u0‖ ≤ ‖V u‖ := by
    intro u hu
    have h1 := norm_sub_norm_le (V u0) (V u)
    have h2 : ‖V u0 - V u‖ = ‖V u - V u0‖ := norm_sub_rev _ _
    have h3 := hVmv u hu
    linarith [h1, h2, h3, hkey, hMle]
  have hXle : ∀ u ∈ Set.Icc (0 : ℝ) h, ‖X u‖ ≤ 3 * ‖V u0‖ := by
    intro u hu
    have h1 := hXb u hu
    nlinarith [h1, hMle, hh1, norm_nonneg (V u0)]
  exact ⟨hVlower, hVle, hXle⟩

end RieszChaos
