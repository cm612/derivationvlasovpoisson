module

public import ThermalChaos.Infra.Flow.Local

@[expose] public section
namespace ThermalChaos.FlowProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

/-- Initial lift and projected configuration, as in FlowProofs blueprint. -/
def liftConfig (g : Geometry) {N : ℕ} (Z : Config g N) : LiftConfig N := fun i => lift g (Z i)

noncomputable def projectConfig (g : Geometry) {N : ℕ} (Z : LiftConfig N) : Config g N :=
  fun i => project g (Z i)

def liftSurvives (g : Geometry) (s : Sign) {N : ℕ} (t : ℝ) (Z : LiftConfig N) : Prop :=
  0 ≤ t ∧ ∃ S : ℝ, t < S ∧ ∃ γ, TrajectoryOn g s Z S γ

noncomputable def liftFlow (g : Geometry) (s : Sign) {N : ℕ} (t : ℝ) (Z : LiftConfig N) : LiftConfig N := by
  classical
  exact if h : liftSurvives g s t Z then Classical.choose (Classical.choose_spec h.2).2 t else Z

theorem liveLift_eq_liftFlow (g : Geometry) (s : Sign) {N : ℕ} (t : ℝ) (Z : Config g N) :
    liveLift g s t Z = liftFlow g s t (liftConfig g Z) := by
  rfl

/-- FB1. -/
theorem fb_liftFlow_eq (g : Geometry) (hg : ValidGeometry g) (s : Sign) {N : ℕ} (Z : LiftConfig N)
    (S : ℝ) (γ : ℝ → LiftConfig N) (hγ : TrajectoryOn g s Z S γ) (t : ℝ) (ht : t ∈ Icc 0 S)
    (hs : liftSurvives g s t Z) : liftFlow g s t Z = γ t := by
  unfold liftFlow
  rw [dif_pos hs]
  let S' := Classical.choose hs.2
  let γ' := Classical.choose (Classical.choose_spec hs.2).2
  have hS' : t<S' := (Classical.choose_spec hs.2).1
  have hγ' : TrajectoryOn g s Z S' γ' := Classical.choose_spec (Classical.choose_spec hs.2).2
  exact fa_unique g hg s N Z S' S γ' γ hγ' hγ t ⟨ht.1,le_min hS'.le ht.2⟩

/-- The lifetime/survival equivalence is valid even at collision states. -/
theorem fb_survives_iff (g : Geometry) (s : Sign) {N : ℕ} (Z : Config g N) (t : ℝ) (ht : 0≤t) :
    survives g s t Z ↔ ENNReal.ofReal t < lifetime g s Z := by
  constructor
  · rintro ⟨_,S,htS,γ,hγ⟩
    have hS : ENNReal.ofReal S≤lifetime g s Z := le_sSup ⟨S,rfl,γ,hγ⟩
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).mpr htS |>.trans_le hS
  · intro h
    obtain ⟨r,⟨S,rfl,γ,hγ⟩,hr⟩ := lt_sSup_iff.mp h
    exact ⟨ht,S,(ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).mp hr,γ,hγ⟩

/-- FB2. -/
theorem fb_lifetime_survives (g : Geometry) (hg : ValidGeometry g) (s : Sign) (N : ℕ) (hN : 2 ≤ N)
    (Z : Config g N) (hd : distinct g (liftConfig g Z)) :
    0 < lifetime g s Z ∧ ∀ t : ℝ, 0 ≤ t → (survives g s t Z ↔ ENNReal.ofReal t < lifetime g s Z) := by
  obtain ⟨S,γ,hγ⟩ := fa_local_exist g hg s N (liftConfig g Z) hd
  exact ⟨(ENNReal.ofReal_pos.mpr hγ.1).trans_le (le_sSup ⟨S,rfl,γ,hγ⟩),fun t ht=>fb_survives_iff g s Z t ht⟩

/-- A trajectory can be shortened to any positive subinterval from zero. -/
theorem fb_restrict (g : Geometry) (s : Sign) {N : ℕ} (Z : LiftConfig N) (S T : ℝ)
    (γ : ℝ→LiftConfig N) (h : TrajectoryOn g s Z S γ) (hT : 0<T) (hTS : T≤S) :
    TrajectoryOn g s Z T γ := by
  have hm := Icc_subset_Icc (le_refl (0:ℝ)) hTS
  exact ⟨hT,h.2.1,h.2.2.1.mono hm,fun t ht=>⟨(h.2.2.2 t (hm ht)).1,(h.2.2.2 t (hm ht)).2.mono hm⟩⟩

/-- FB3. -/
theorem fb_trajectory_restrict (g : Geometry) (hg : ValidGeometry g) (s : Sign) (N : ℕ) (Z : Config g N)
    (T : ℝ) (hT : 0 < T) (hs : survives g s T Z) :
    TrajectoryOn g s (liftConfig g Z) T (fun t => liveLift g s t Z) := by
  obtain ⟨_,S,hTS,γ,hγ⟩ := hs
  have hg' := fb_restrict g s (liftConfig g Z) S T γ hγ hT hTS.le
  have he (t : ℝ) (ht : t∈Icc 0 T) : liveLift g s t Z=γ t := by
    rw [liveLift_eq_liftFlow]
    exact fb_liftFlow_eq g hg s (liftConfig g Z) S γ hγ t ⟨ht.1,ht.2.trans hTS.le⟩ ⟨ht.1,S,ht.2.trans_lt hTS,γ,hγ⟩
  refine ⟨hT,(he 0 ⟨le_rfl,hT.le⟩).trans hg'.2.1,hg'.2.2.1.congr he,?_⟩
  intro t ht
  dsimp only
  rw [he t ht]
  exact ⟨(hg'.2.2.2 t ht).1,(hg'.2.2.2 t ht).2.congr he (he t ht)⟩

/-- Assembly of the frozen lifetime theorem; the second clause includes
colliding initial arrays, for which survival and lifetime are both zero. -/
theorem fb_assembled (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (N : ℕ) (hN : 2 ≤ N) :
    (∀ Z : Config g N, distinct g (fun i => lift g (Z i)) → 0 < lifetime g s Z) ∧
    (∀ (Z : Config g N) (t : ℝ), 0 ≤ t →
      (survives g s t Z ↔ ENNReal.ofReal t < lifetime g s Z)) ∧
    ∀ (Z : Config g N) (T : ℝ), 0 < T → survives g s T Z →
      TrajectoryOn g s (fun i => lift g (Z i)) T (fun t => liveLift g s t Z) :=
  ⟨fun Z hd=>(fb_lifetime_survives g hg s N hN Z hd).1,fb_survives_iff g s,
    fb_trajectory_restrict g hg s N⟩

end ThermalChaos.FlowProofs
