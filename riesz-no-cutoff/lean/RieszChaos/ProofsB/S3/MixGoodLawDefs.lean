module

public import RieszChaos.ProofsB.Cut.CutMicroRows
public import RieszChaos.ProofsB.FlatVlasovFrame
public import RieszChaos.ProofsB.FlatOperatorBounds
public import RieszChaos.ProofsB.FlatBasic
public import RieszChaos.ProofsB.FlatPullbackAux
public import RieszChaos.ProofsB.StrongProfile.SFTransportBounds
public import RieszChaos.Proofs.Mass
public import RieszChaos.ProofsB.S3.GoodMeasure

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal

namespace RieszChaos.ProofsB.MixAdapters

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

/-! ## The mixture weight and the mixture component -/

/-- The mixture weight `η_N = min (1/2, N^{-2})` of `CutMixture`. -/
noncomputable def mixWeight (N : ℕ) : ℝ :=
  min (1 / 2 : ℝ) ((N : ℝ) ^ (-2 : ℝ))

lemma mixWeight_le_half (N : ℕ) : mixWeight N ≤ (1 / 2 : ℝ) :=
  min_le_left _ _

lemma mixWeight_le_inv_sq (N : ℕ) : mixWeight N ≤ (N : ℝ) ^ (-2 : ℝ) :=
  min_le_right _ _

lemma mixWeight_pos {N : ℕ} (hN : 1 ≤ N) : 0 < mixWeight N := by
  unfold mixWeight
  refine lt_min (by norm_num) ?_
  exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _

lemma mixWeight_nonneg (N : ℕ) : 0 ≤ mixWeight N := by
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · rw [show mixWeight 0 = 0 by norm_num [mixWeight]]
  · exact (mixWeight_pos (by omega)).le

lemma mixWeight_lt_one (N : ℕ) : mixWeight N < 1 :=
  lt_of_le_of_lt (mixWeight_le_half N) (by norm_num)

lemma one_sub_mixWeight_nonneg (N : ℕ) : 0 ≤ 1 - mixWeight N :=
  sub_nonneg.mpr (mixWeight_lt_one N).le

lemma one_sub_mixWeight_ge_half (N : ℕ) : (1 / 2 : ℝ) ≤ 1 - mixWeight N := by
  linarith [mixWeight_le_half N]

lemma one_sub_mixWeight_pos (N : ℕ) : 0 < 1 - mixWeight N :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (one_sub_mixWeight_ge_half N)

/-- The transported second component `h_t = G ∘ Φ_{0,t}` of the mixture. -/
noncomputable def mixComp (G : Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
    (z : Phase) : ℝ :=
  G (Φ 0 t z)

/-- A `CutMixture` (with `T > 0`) gives a `FlatProfile` for `g`. -/
theorem flatProfile_of_cutMixture {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ}
    (hT : 0 < T) (hMix : CutMixture α T g Φ F) : FlatProfile α T g where
  hT := hT
  nonnegative := hMix.nonnegative
  classical := hMix.classical
  schwartz := hMix.schwartz
  initial_mass_one := hMix.mass
  flat := hMix.flat

lemma mix_density_eq {T : ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    (hF : ∀ (N : ℕ) (t : ℝ) (z : Phase), t ∈ profileTimeInterval T →
      F N t z = (1 - mixWeight N) * g t z + mixWeight N * mixComp G Φ t z)
    (N : ℕ) {t : ℝ} (ht : t ∈ profileTimeInterval T) (z : Phase) :
    F N t z = (1 - mixWeight N) * g t z + mixWeight N * G (Φ 0 t z) :=
  hF N t z ht

/-! ## Growth of the characteristic flow of `g` -/

/-- The clamped field `flowClampedRieszField` is jointly continuous. -/
lemma flat_clampedField_continuous {α T : ℝ} {g : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hflat : FlatProfile α T g) :
    Continuous (fun p : ℝ × Pos => flowClampedRieszField α T g p.1 p.2) := by
  have hc := RieszChaos.FlatM4.rieszField_continuousOn hα hflat
  have hmap : Continuous (fun p : ℝ × Pos => (flowClamp T p.1, p.2)) :=
    ((continuous_flowClamp T).comp continuous_fst).prodMk continuous_snd
  have hcomp : ContinuousOn (fun p : ℝ × Pos => flowClampedRieszField α T g p.1 p.2)
      (Set.univ : Set (ℝ × Pos)) := by
    refine hc.comp hmap.continuousOn (fun p _ => ?_)
    exact ⟨flowClamp_mem hflat.hT p.1, Set.mem_univ _⟩
  simpa [flowClampedRieszField] using continuousOn_univ.mp hcomp

/-- The clamped field is uniformly bounded. -/
lemma flat_clampedField_bounded {α T : ℝ} {g : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hflat : FlatProfile α T g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ∀ x : Pos,
      ‖flowClampedRieszField α T g t x‖ ≤ M := by
  obtain ⟨C, hC0, hC⟩ := RieszChaos.FlatM4.flat_field_bounded hflat hα
  refine ⟨C, hC0, fun t x => ?_⟩
  simpa [flowClampedRieszField] using hC (flowClamp T t) (flowClamp_mem hflat.hT t) x

/-- The clamped field is uniformly Lipschitz in the spatial variable. -/
lemma flat_clampedField_lipschitz {α T : ℝ} {g : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hflat : FlatProfile α T g) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (t : ℝ) (x y : Pos),
      ‖flowClampedRieszField α T g t x - flowClampedRieszField α T g t y‖ ≤
        L * ‖x - y‖ := by
  obtain ⟨K, hK0, hK⟩ := RieszChaos.FlatM4.exists_rieszFieldDeriv_bound hα hflat
  refine ⟨K, hK0, fun t x y => ?_⟩
  let s : ℝ := flowClamp T t
  have hs : s ∈ profileTimeInterval T := flowClamp_mem hflat.hT t
  have hf : Differentiable ℝ (fun x' : Pos => rieszField α g s x') :=
    fun x' => (RieszChaos.FlatM4.rieszField_hasFDerivAt hα hflat hs x').differentiableAt
  have hfd : ∀ x' : Pos, ‖fderiv ℝ (fun x' : Pos => rieszField α g s x') x'‖ ≤ K := by
    intro x'
    rw [(RieszChaos.FlatM4.rieszField_hasFDerivAt hα hflat hs x').fderiv]
    exact hK s hs x'
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le
    (f := fun x' : Pos => rieszField α g s x') (s := Set.univ)
    (fun x' _ => hf x') (fun x' _ => hfd x') convex_univ
    (Set.mem_univ y) (Set.mem_univ x)
  simpa [flowClampedRieszField, s] using h

/-- Forward displacement bound of the characteristic flow `Φ_{t,0}`:
`‖Φ t 0 w‖ ≤ C (1 + ‖w‖)` uniformly on `[0,T+1]`. -/
lemma mix_flow_forward_growth {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hflat : FlatProfile α T g)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T g)) Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ w : Phase,
      ‖Φ t 0 w‖ ≤ C * (1 + ‖w‖) := by
  obtain ⟨M, hM0, hM⟩ := flat_clampedField_bounded hα hflat
  let S : ℝ := T + 1
  have hS0 : 0 ≤ S := by dsimp [S]; linarith [hflat.hT]
  let C : ℝ := 2 + S + M * S ^ 2 + M * S
  have hMS : 0 ≤ M * S := mul_nonneg hM0 hS0
  have hMS2 : 0 ≤ M * S ^ 2 := mul_nonneg hM0 (sq_nonneg S)
  have hC0 : 0 ≤ C := by dsimp [C]; linarith
  have hC1 : (1 : ℝ) ≤ C := by dsimp [C]; linarith
  have hCge : 1 + S ≤ C := by dsimp [C]; linarith
  have hCMS : M * S ≤ C := by dsimp [C]; linarith
  have hCMS2 : M * S ^ 2 ≤ C := by dsimp [C]; linarith
  refine ⟨C, hC0, ?_⟩
  intro t ht w
  have hS : t ≤ S := ht.2
  have ht0 : 0 ≤ t := ht.1
  have hvel := RieszChaos.I1.sp_flow_forward_vel_bound hclamped hM ht0 w
  have hpos := RieszChaos.I1.sp_flow_forward_pos_bound hclamped hM ht0 w
  have hw2 : ‖w.2‖ ≤ ‖w‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  have hw1 : ‖w.1‖ ≤ ‖w‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have hvel' : ‖(Φ t 0 w).2‖ ≤ ‖w‖ + M * S := by
    have htri : ‖(Φ t 0 w).2‖ ≤ ‖(Φ t 0 w).2 - w.2‖ + ‖w.2‖ := by
      have hEq : ‖(Φ t 0 w).2‖ = ‖((Φ t 0 w).2 - w.2) + w.2‖ := by
        congr 1; abel
      rw [hEq]; exact norm_add_le _ _
    have h1 : M * t ≤ M * S := mul_le_mul_of_nonneg_left hS hM0
    linarith
  have hpos' : ‖(Φ t 0 w).1‖ ≤ (1 + S) * ‖w‖ + M * S ^ 2 := by
    have htri : ‖(Φ t 0 w).1‖ ≤ ‖(Φ t 0 w).1 - w.1‖ + ‖w.1‖ := by
      have hEq : ‖(Φ t 0 w).1‖ = ‖((Φ t 0 w).1 - w.1) + w.1‖ := by
        congr 1; abel
      rw [hEq]; exact norm_add_le _ _
    have h2 : t * (‖w.2‖ + M * t) ≤ S * ‖w‖ + M * S ^ 2 := by
      have hMt : M * t ≤ M * S := mul_le_mul_of_nonneg_left hS hM0
      have h12 : ‖w.2‖ + M * t ≤ ‖w‖ + M * S := by linarith
      calc t * (‖w.2‖ + M * t) ≤ S * (‖w‖ + M * S) :=
            mul_le_mul hS h12 (by positivity) hS0
        _ = S * ‖w‖ + M * S ^ 2 := by ring
    linarith [htri, hw1, hpos]
  have hw0 : 0 ≤ ‖w‖ := norm_nonneg w
  have hp : ‖(Φ t 0 w).1‖ ≤ C * (1 + ‖w‖) := by
    calc ‖(Φ t 0 w).1‖ ≤ (1 + S) * ‖w‖ + M * S ^ 2 := hpos'
      _ ≤ C * ‖w‖ + C := by
          have h1 : (1 + S) * ‖w‖ ≤ C * ‖w‖ :=
            mul_le_mul_of_nonneg_right hCge hw0
          linarith
      _ = C * (1 + ‖w‖) := by ring
  have hv : ‖(Φ t 0 w).2‖ ≤ C * (1 + ‖w‖) := by
    calc ‖(Φ t 0 w).2‖ ≤ ‖w‖ + M * S := hvel'
      _ ≤ C * ‖w‖ + C := by
          have h1 : ‖w‖ ≤ C * ‖w‖ := by
            have := mul_le_mul_of_nonneg_right hC1 hw0
            simpa [one_mul] using this
          linarith
      _ = C * (1 + ‖w‖) := by ring
  rw [Prod.norm_def]
  exact max_le hp hv

/-- Backward displacement bound of the characteristic flow `Φ_{0,t}`:
`‖Φ 0 t z‖ ≤ C (1 + ‖z‖)` uniformly on `[0,T+1]`. -/
lemma mix_flow_backward_growth {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hflat : FlatProfile α T g)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T g)) Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖Φ 0 t z‖ ≤ C * (1 + ‖z‖) := by
  obtain ⟨M, hM0, hM⟩ := flat_clampedField_bounded hα hflat
  obtain ⟨L, hL0, hL⟩ := flat_clampedField_lipschitz hα hflat
  have hcont := flat_clampedField_continuous (T := T) hα hflat
  let S : ℝ := T + 1
  have hS0 : 0 ≤ S := by dsimp [S]; linarith [hflat.hT]
  let C : ℝ := 2 + S + M * S + 2 * M * S ^ 2
  have hMS : 0 ≤ M * S := mul_nonneg hM0 hS0
  have hMS2 : 0 ≤ M * S ^ 2 := mul_nonneg hM0 (sq_nonneg S)
  have hC0 : 0 ≤ C := by dsimp [C]; linarith
  have hC1 : (1 : ℝ) ≤ C := by dsimp [C]; linarith
  have hCge : 1 + S ≤ C := by dsimp [C]; linarith
  have hCMS : M * S ≤ C := by dsimp [C]; linarith
  have hCMS2 : 2 * M * S ^ 2 ≤ C := by dsimp [C]; linarith
  refine ⟨C, hC0, ?_⟩
  intro t ht z
  have hS : t ≤ S := ht.2
  have ht0 : 0 ≤ t := ht.1
  have hvel := RieszChaos.I1.sp_flow_backward_vel_bound (E := flowClampedRieszField α T g)
    hL0 hcont hL hclamped hM ht0 z
  have hpos := RieszChaos.I1.sp_flow_backward_pos_bound (E := flowClampedRieszField α T g)
    hL0 hcont hL hclamped hM ht0 z
  have hz2 : ‖z.2‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  have hz1 : ‖z.1‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have hvel' : ‖(Φ 0 t z).2‖ ≤ ‖z‖ + M * S := by
    have htri : ‖(Φ 0 t z).2‖ ≤ ‖(Φ 0 t z).2 - z.2‖ + ‖z.2‖ := by
      have hEq : ‖(Φ 0 t z).2‖ = ‖((Φ 0 t z).2 - z.2) + z.2‖ := by
        congr 1; abel
      rw [hEq]; exact norm_add_le _ _
    have h1 : M * t ≤ M * S := mul_le_mul_of_nonneg_left hS hM0
    linarith
  have hpos' : ‖(Φ 0 t z).1‖ ≤ (1 + S) * ‖z‖ + 2 * M * S ^ 2 := by
    have htri : ‖(Φ 0 t z).1‖ ≤ ‖(Φ 0 t z).1 - z.1‖ + ‖z.1‖ := by
      have hEq : ‖(Φ 0 t z).1‖ = ‖((Φ 0 t z).1 - z.1) + z.1‖ := by
        congr 1; abel
      rw [hEq]; exact norm_add_le _ _
    have h2 : t * (‖z.2‖ + 2 * M * t) ≤ S * ‖z‖ + 2 * M * S ^ 2 := by
      have hMt : 2 * M * t ≤ 2 * M * S := by gcongr
      have h12 : ‖z.2‖ + 2 * M * t ≤ ‖z‖ + 2 * M * S := by linarith
      calc t * (‖z.2‖ + 2 * M * t) ≤ S * (‖z‖ + 2 * M * S) :=
            mul_le_mul hS h12 (by positivity) hS0
        _ = S * ‖z‖ + 2 * M * S ^ 2 := by ring
    have h3 : ‖(Φ 0 t z).1‖ ≤ (S * ‖z‖ + 2 * M * S ^ 2) + ‖z‖ := by linarith
    linarith
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hp : ‖(Φ 0 t z).1‖ ≤ C * (1 + ‖z‖) := by
    calc ‖(Φ 0 t z).1‖ ≤ (1 + S) * ‖z‖ + 2 * M * S ^ 2 := hpos'
      _ ≤ C * ‖z‖ + C := by
          have h1 : (1 + S) * ‖z‖ ≤ C * ‖z‖ :=
            mul_le_mul_of_nonneg_right hCge hz0
          linarith
      _ = C * (1 + ‖z‖) := by ring
  have hv : ‖(Φ 0 t z).2‖ ≤ C * (1 + ‖z‖) := by
    calc ‖(Φ 0 t z).2‖ ≤ ‖z‖ + M * S := hvel'
      _ ≤ C * ‖z‖ + C := by
          have h1 : ‖z‖ ≤ C * ‖z‖ := by
            have := mul_le_mul_of_nonneg_right hC1 hz0
            simpa [one_mul] using this
          linarith
      _ = C * (1 + ‖z‖) := by ring
  rw [Prod.norm_def]
  exact max_le hp hv

/-- Uniform Lipschitz bound of the flat-profile field on the profile interval. -/
lemma flat_field_lipschitz_profile {α T : ℝ} {g : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hflat : FlatProfile α T g) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ profileTimeInterval T, ∀ x y : Pos,
      ‖rieszField α g t x - rieszField α g t y‖ ≤ L * ‖x - y‖ := by
  obtain ⟨L, hL0, hL⟩ := flat_clampedField_lipschitz hα hflat
  refine ⟨L, hL0, fun t ht x y => ?_⟩
  simpa [flowClampedRieszField, flowClamp_eq_of_mem ht] using hL t x y

end RieszChaos.ProofsB.MixAdapters
