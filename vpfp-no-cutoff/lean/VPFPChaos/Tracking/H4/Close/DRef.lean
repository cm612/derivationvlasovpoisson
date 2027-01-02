module

public import VPFPChaos.Tracking.H4.Close.DBridge
public import VPFPChaos.Tracking.H4.Close.DBounds
public import VPFPChaos.Tracking.H4.Close.DWeight
public import VPFPChaos.Tracking.H4.Close.DFamily
public import VPFPChaos.Tracking.H4.Close.DAlive
public import VPFPChaos.Tracking.H2.Close.FinG2

/-!
# Reference pushforward, alive bounds and uniform constants for the densities

The reference family of the density construction is the killed weight `G = trkH4d_Wcl`, pushed
forward by the sub-configuration `X = trkH4d_Xs`. On `[0,t]`, with `t > 0`, this is `trkH2_hk`.
On the support of the killed weight the regular configuration is alive, so the source and the flux
vector are bounded by explicit constants.

Main declarations: `trkH4d_pf_ref`, `trkH4d_alive_R`, `trkH4d_src_le`, `trkH4d_V_le`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set Filter
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface VPFPChaos.Tracking.H2.Close VPFPChaos.Tracking.H2

/-- Clamping a time in `[0,t]` is the identity. -/
lemma trkH4d_clamp_eq {t s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) : max 0 (min t s) = s := by
  rw [min_eq_right hs.2, max_eq_right hs.1]

/-- The sub-configuration of the regular process, the reference sample map. -/
noncomputable def trkH4d_Xs {n k : ℕ} (hk : k ≤ n) (N : ℕ) (hN0 : 0 < N) (hn : 0 < n) (ν : ℝ)
    (hν : 0 < ν) (t : ℝ) (p : ℝ × (Config n × Noise n)) : Fin k → Phase :=
  trkH2_sub hk (trkH4d_Rcl N n hN0 hn ν hν t p)

/-- The regular configuration at the unclamped time `s`, as a function of the sample. -/
noncomputable def trkH4d_zR (N n : ℕ) (hN0 : 0 < N) (hn : 0 < n) (ν : ℝ) (hν : 0 < ν)
    (ω : Config n × Noise n) (s : ℝ) : Config n :=
  trkH2a_R N n hN0 hn ν hν ω s.toNNReal

/-- The reference pushforward of the killed weight is the marginal `h_k(s)`, for `0 < t`. -/
theorem trkH4d_pf_ref {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T t ν α : ℝ} {E : ℝ → Pos → Pos}
    {n k : ℕ} (hφ : trkH2_Mollifier φ) (hN : 1 ≤ N)
    (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    (hN0 : 0 < N) (hn : 0 < n) (hν : 0 < ν) (hT : 0 ≤ T) (hk : k ≤ n)
    {fIn : Phase → ℝ} [IsProbabilityMeasure (initialMeasure fIn)]
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W)
    (Z : Config n × Noise n → ℝ → Config n)
    (hsol : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH2_IsSolN N ν T ω.1 ω.2 (Z ω))
    (htT : t ≤ T) (ht : 0 < t)
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} (hB : trkH2_Backward ν t E u Gfun)
    {mfun : ℝ → ℝ} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) :
    trkH2_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s
      = trkH4d_pf (sampleLaw n fIn W) (trkH4d_Xs hk N hN0 hn ν hν t)
          (trkH4d_Wcl φ m N b M0 T E n hN0 hn ν hν k Gfun α t u mfun) s := by
  rw [trkH4d_hk_eq_map hφ hN hE hN0 hn hν hT hk W hW Z hsol htT ht hB s hs]
  unfold trkH4d_pf trkH4d_Xs trkH4d_Rcl trkH4d_Wcl
  simp only [trkH4d_clamp_eq hs]

/-- On the support of the killed weight, the regular configuration is alive at time `s`: its
pairwise distances are at least `N^{-4}` and its `c`-values are bounded by `B`. -/
theorem trkH4d_alive_R {φ : Pos → ℝ} {m b M0 T : ℝ} {N : ℕ} {E : ℝ → Pos → Pos} {n : ℕ}
    (hN0 : 0 < N) (hn : 0 < n) {ν : ℝ} (hν : 0 < ν) {k : ℕ} {Gfun : ℝ → Phase → Pos}
    {α t : ℝ} {u : ℝ → Phase → ℝ} {mfun : ℝ → ℝ} (Z : Config n × Noise n → ℝ → Config n)
    (ω : Config n × Noise n)
    (hω : ∀ s ∈ Icc (0 : ℝ) T,
      (trkH2_chi φ m N b M0 T E (Z ω) s = 1 ↔
          ENNReal.ofReal s < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν ω) ∧
        (ENNReal.ofReal s < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν ω →
          Z ω s = trkH2a_R N n hN0 hn ν hν ω s.toNNReal))
    {s : ℝ} (hs0 : 0 ≤ s) (hsT : s ≤ T)
    (hw : trkH2a_wR φ m N b M0 T E n hN0 hn ν hν k Gfun α t s u mfun ω ≠ 0) :
    (∀ i j, i ≠ j → (N : ℝ) ^ (-4 : ℝ) ≤ ‖(trkH4d_zR N n hN0 hn ν hν ω s i).1
        - (trkH4d_zR N n hN0 hn ν hν ω s j).1‖) ∧
      (∀ i, ‖trkH2_c φ (trkH2_a N) N E (fun _ => trkH4d_zR N n hN0 hn ν hν ω s) s i‖
        ≤ trkH2_B b N) := by
  have hlive := trkH4d_alive_of_wR_ne (φ := φ) (m := m) (b := b) (M0 := M0) (T := T) (E := E)
    hN0 hn hν (k := k) (Gfun := Gfun) (α := α) (t := t) (u := u) (mfun := mfun) ω hw
  have hchi := (hω s ⟨hs0, hsT⟩).1.2 hlive
  have hlt : s < trkH2_tau φ m N b M0 T E (Z ω) := by
    unfold trkH2_chi at hchi
    by_contra h
    rw [if_neg h] at hchi
    norm_num at hchi
  obtain ⟨hc, -, -, hsep⟩ :=
    trkH2_alive_bounds (φ := φ) (m := m) (b := b) (M0 := M0) (T := T) (E := E) (N := N) (Z ω)
      hs0 hsT hlt
  have hZR : Z ω s = trkH4d_zR N n hN0 hn ν hν ω s := (hω s ⟨hs0, hsT⟩).2 hlive
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · have h := (hsep i j hij).le
    rw [hZR] at h
    exact h
  · have e : trkH2_c φ (trkH2_a N) N E (fun _ => trkH4d_zR N n hN0 hn ν hν ω s) s i
        = trkH2_c φ (trkH2_a N) N E (Z ω) s i := by
      unfold trkH2_c trkH2_D
      rw [hZR]
    rw [e]
    exact (hc i).le

/-- Constant bounding the source on the killed support. -/
noncomputable def trkH4d_Cs (α ν : ℝ) (N n k : ℕ) (B Mg : ℝ) : ℝ :=
  |α| * (k * (B * Mg)) + |α| * (n * (n * ((N : ℝ) ^ 8 * Mg))) + |ν| * α ^ 2 * (n * Mg ^ 2)

/-- Constant bounding the flux vector on the killed support. -/
noncomputable def trkH4d_Cv (B : ℝ) (N n : ℕ) : ℝ := B + n * (N : ℝ) ^ 8

/-- The frozen source on a separated configuration is bounded by `trkH4d_Cs`. -/
theorem trkH4d_src_le {φ : Pos → ℝ} {N n k : ℕ} {ν α : ℝ} {E : ℝ → Pos → Pos}
    (hφ : trkH2_Mollifier φ) (hN : 2 ≤ N) {Gfun : ℝ → Phase → Pos} (hk : k ≤ n) {s B Mg : ℝ}
    (hB0 : 0 ≤ B) (hMg0 : 0 ≤ Mg) (hG : ∀ w : Phase, ‖Gfun s w‖ ≤ Mg) (z : Fin n → Phase)
    (hsep : ∀ i j : Fin n, i ≠ j → (N : ℝ) ^ (-4 : ℝ) ≤ ‖(z i).1 - (z j).1‖)
    (hBc : ∀ i : Fin n, ‖trkH2_c φ (trkH2_a N) N E (fun _ => z) s i‖ ≤ B) :
    |trkH2_sourceAt φ N ν E k hk α Gfun s z| ≤ trkH4d_Cs α ν N n k B Mg :=
  trkH2f_source_le hφ hN hk hB0 hMg0 hG z hsep hBc

/-- The frozen flux vector on a separated configuration is bounded by `trkH4d_Cv`. -/
theorem trkH4d_V_le {φ : Pos → ℝ} {N n k : ℕ} {E : ℝ → Pos → Pos} (hφ : trkH2_Mollifier φ)
    (hN : 2 ≤ N) {s B : ℝ} (hk : k ≤ n) (z : Fin n → Phase) (i : Fin k)
    (hsep : ∀ i j : Fin n, i ≠ j → (N : ℝ) ^ (-4 : ℝ) ≤ ‖(z i).1 - (z j).1‖)
    (hBc : ∀ i : Fin n, ‖trkH2_c φ (trkH2_a N) N E (fun _ => z) s i‖ ≤ B) :
    ‖trkH2_Vfro φ N E hk i s z‖ ≤ trkH4d_Cv B N n := by
  unfold trkH2_Vfro trkH4d_Cv
  refine (norm_add_le _ _).trans ?_
  exact add_le_add (hBc (Fin.castLE hk i)) (trkH2f_pair_sum_le hφ hN z hsep i)

end VPFPChaos.Tracking.H4.Close
