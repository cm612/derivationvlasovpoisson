import VPFPChaos.Limit.Translate
import VPFPChaos.Limit.Field
import VPFPChaos.Limit.Gronwall
import VPFPChaos.Setting.Limit
open CoulombCutoff MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
namespace VPFPChaos

/-- The Duhamel map for a bounded Borel field `E` (paper L240): `S_t f_in - ∫_0^t S_{t-s} ∇_v·(E_s h_s) ds`. -/
noncomputable def duhamel (σ : ℝ) (fIn : Phase → ℝ) (E : ℝ → Pos → Pos) (h : ℝ → Phase → ℝ)
    (t : ℝ) (z : Phase) : ℝ :=
  Sfree σ t fIn z - ∫ s in (0 : ℝ)..t, SdivV σ (t - s) (fun w => h s w • E s w.1) z

/-- A family bounded in `B`: jointly measurable, periodic, bounded in `B` on `[0,T]`. No continuity in time is required. -/
structure BSolution (G : Geometry) (T : ℝ) (h : ℝ → Phase → ℝ) (Bd : ℝ) : Prop where
  meas : Measurable fun p : ℝ × Phase => h p.1 p.2
  periodic : ∀ t, ∀ y ∈ G.periods, ∀ z : Phase, h t (z.1 + y, z.2) = h t z
  bound : ∀ t ∈ Icc (0 : ℝ) T, normB G (h t) ≤ ENNReal.ofReal Bd

theorem duhamel_measurable (σ : ℝ) {fIn : Phase → ℝ} (hf : Measurable fIn) {E : ℝ → Pos → Pos}
    (hE : Measurable fun p : ℝ × Pos => E p.1 p.2) {h : ℝ → Phase → ℝ} (hh : Measurable fun p : ℝ × Phase => h p.1 p.2) :
    Measurable fun p : ℝ × Phase => duhamel σ fIn E h p.1 p.2 := by sorry

theorem duhamel_estimate (G : Geometry) (σ : ℝ) (hσ : 0 < σ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ), T ∈ Ioc (0 : ℝ) 1 →
    ∀ (F : ℝ → Phase → Pos), Measurable (fun p : ℝ × Phase => F p.1 p.2) →
      (∀ t, ∀ y ∈ G.periods, ∀ z : Phase, F t (z.1 + y, z.2) = F t z) →
      (∃ K : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) T, normB G (F t) ≤ K) →
      ∀ t ∈ Icc (0 : ℝ) T,
        (∀ᵐ z ∂(volume.restrict G.domain), IntervalIntegrable (fun s => SdivV σ (t - s) (F s) z) volume 0 t) ∧
        normB G (fun z => ∫ s in (0 : ℝ)..t, SdivV σ (t - s) (F s) z)
          ≤ ENNReal.ofReal C * ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) * normB G (F s) := by sorry

/-- Pairing of `S_τ` with a bounded function. -/
theorem Sfree_pairing (G : Geometry) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {h : Phase → ℝ} (hh : Measurable h)
    (hper : ∀ y ∈ G.periods, ∀ z : Phase, h (z.1 + y, z.2) = h z) (hfin : ∫⁻ z in G.domain, ‖h z‖ₑ < ⊤)
    {g : Phase → ℝ} (hg : Measurable g) {C0 : ℝ} (hC0 : ∀ z, |g z| ≤ C0)
    (hgper : ∀ y ∈ G.periods, ∀ z : Phase, g (z.1 + y, z.2) = g z) :
    ∫ z in G.domain, Sfree σ τ h z * g z = ∫ z in G.domain, h z * Pfree σ τ g z := by sorry

/-- Pairing of `S_τ ∇_v·` with a bounded function. -/
theorem SdivV_pairing (G : Geometry) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {F : Phase → Pos} (hF : Measurable F)
    (hper : ∀ y ∈ G.periods, ∀ z : Phase, F (z.1 + y, z.2) = F z) (hfin : ∫⁻ z in G.domain, ‖F z‖ₑ < ⊤)
    {g : Phase → ℝ} (hg : Measurable g) {C0 : ℝ} (hC0 : ∀ z, |g z| ≤ C0)
    (hgper : ∀ y ∈ G.periods, ∀ z : Phase, g (z.1 + y, z.2) = g z) :
    ∫ z in G.domain, SdivV σ τ F z * g z
      = -∫ z in G.domain, inner ℝ (F z) (gradient (fun v => Pfree σ τ g (z.1, v)) z.2) := by sorry

/-- Continuity in time of the backward operators on a bounded continuous function. -/
theorem Pfree_time_continuous {σ : ℝ} (hσ : 0 < σ) {g : Phase → ℝ} (hg : Continuous g) {C0 : ℝ} (hC0 : ∀ z, |g z| ≤ C0)
    (z : Phase) : ContinuousOn (fun τ => Pfree σ τ g z) (Ici 0) ∧
      ContinuousOn (fun τ => gradient (fun v => Pfree σ τ g (z.1, v)) z.2) (Ioi 0) := by sorry

/-- **Weak continuity in time** of a solution of the linear Duhamel equation. -/
theorem duhamel_weak_continuous (G : Geometry) {σ : ℝ} (hσ : 0 < σ) {T : ℝ} (hT : T ∈ Ioc (0 : ℝ) 1)
    {E : ℝ → Pos → Pos} (hE : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (hEper : ∀ t, ∀ y ∈ G.periods, ∀ x : Pos, E t (x + y) = E t x) {M : ℝ}
    (hM : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖E t x‖ ≤ M) {fIn : Phase → ℝ} (hf : Measurable fIn)
    (hper : ∀ y ∈ G.periods, ∀ z : Phase, fIn (z.1 + y, z.2) = fIn z) (hfin : normB G fIn < ⊤)
    {h : ℝ → Phase → ℝ} {Bd : ℝ} (hh : BSolution G T h Bd)
    (hdu : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ z ∂(volume.restrict G.domain), h t z = duhamel σ fIn E h t z)
    {g : Phase → ℝ} (hg : Continuous g) {C0 : ℝ} (hC0 : ∀ z, |g z| ≤ C0)
    (hgper : ∀ y ∈ G.periods, ∀ z : Phase, g (z.1 + y, z.2) = g z) :
    ContinuousOn (fun t => ∫ z in G.domain, h t z * g z) (Icc (0 : ℝ) T) := by sorry

/-- **Joint continuity of the field**, from weak continuity in time and the uniform bound in `B`. -/
theorem field_continuous (I : Interaction) {T : ℝ} {Bd : ℝ} {h : ℝ → Phase → ℝ} (hh : BSolution I.geom T h Bd)
    (hw : ∀ g : Phase → ℝ, Continuous g → (∃ C0, ∀ z, |g z| ≤ C0) →
      (∀ y ∈ I.geom.periods, ∀ z : Phase, g (z.1 + y, z.2) = g z) →
      ContinuousOn (fun t => ∫ z in I.geom.domain, h t z * g z) (Icc (0 : ℝ) T)) :
    ContinuousOn (fun p : ℝ × Pos => fieldOf I h p.1 p.2) (Icc (0 : ℝ) T ×ˢ univ) ∧
    (∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖fieldOf I h t x‖ ≤ M) := by sorry
end VPFPChaos
