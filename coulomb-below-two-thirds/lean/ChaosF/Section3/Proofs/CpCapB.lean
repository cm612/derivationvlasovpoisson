module

public import ChaosF.Section3.Proofs.CpCapA
public import ChaosF.Section3.Proofs.MxPath
public import ChaosF.Section3.Proofs.CpCapB1
public import ChaosF.Section3.Proofs.CpCapB2
public import ChaosF.Section3.MixedDefs

/-! # Part F, Section 3: `capacity_of`, the sources of one slab (FILE CpCapB, prefix `cp_cap_`)

`cp_cap_src` provides, for the boxes `e` of the positive set `𝒞` (each met by a filtered label), the
source paths `X e`, `V e` (the mixed-path position and the reference velocity of the entering label)
with the hypotheses of `cp_pre` on the single slab `[u₀, t₂)`. Off the set `J` of break points the
derivatives are `Xd e u`, `Vd e u`. The clamped paths and their analysis are in CpCapB1, the bounds
in CpCapB2. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

/-- The velocity window: a velocity within `U/2 .. 2U` of the witness, the position within `U/8`,
and the reference velocity moving by at most `U/8`, gives `U/4 ≤ ‖P − V‖ ≤ 8U`. -/
lemma cp_cap_vel_alg {P G W Vu : Pos} {U : ℝ} (h1 : U / 2 ≤ ‖G - W‖) (h2 : ‖G - W‖ ≤ 2 * U)
    (h3 : ‖P - G‖ ≤ U / 8) (h4 : ‖Vu - W‖ ≤ U / 8) :
    U / 4 ≤ ‖P - Vu‖ ∧ ‖P - Vu‖ ≤ 8 * U := by
  have key1 : ‖G - W‖ ≤ ‖P - Vu‖ + ‖P - G‖ + ‖Vu - W‖ := by
    calc ‖G - W‖ = ‖(P - Vu) - (P - G) + (Vu - W)‖ := by congr 1; abel
      _ ≤ ‖(P - Vu) - (P - G)‖ + ‖Vu - W‖ := norm_add_le _ _
      _ ≤ ‖P - Vu‖ + ‖P - G‖ + ‖Vu - W‖ := by linarith [norm_sub_le (P - Vu) (P - G)]
  have key2 : ‖P - Vu‖ ≤ ‖P - G‖ + ‖G - W‖ + ‖Vu - W‖ := by
    calc ‖P - Vu‖ = ‖(P - G) + (G - W) - (Vu - W)‖ := by congr 1; abel
      _ ≤ ‖(P - G) + (G - W)‖ + ‖Vu - W‖ := norm_sub_le _ _
      _ ≤ ‖P - G‖ + ‖G - W‖ + ‖Vu - W‖ := by linarith [norm_add_le (P - G) (G - W)]
  constructor <;> linarith

/-- **The sources of one slab** (`cp_pre` hypotheses for `M = {0}`, `σ = u₀`, `σ' = t₂`, boxes `𝒞`, each met by a filtered label, `hbox`).
The box width `w` is at most `sc eW N` and `8 sc eW N ≤ U`; `Cv` bounds the reference acceleration, `Λ` is at most a constant times the logarithm. -/
theorem cp_cap_src (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR CΛ : ℝ) (hK : RegK T pad Cf cf K) (hCR : 1 ≤ CR) :
    ∃ Cv : ℝ, 0 < Cv ∧ ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f →
    ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t → ∀ (w U Λ u₀ a t₂ : ℝ), 0 < w → w ≤ sc eW N → 8 * sc eW N ≤ U →
    1 ≤ Λ → Λ ≤ CΛ * logScale N → 0 ≤ u₀ → u₀ ≤ t₂ → t₂ ≤ min t (u₀ + a) → ∀ (𝒞 : Finset cp_Lat) (j : cp_Lat → Fin N), (∀ e ∈ 𝒞, D.kind (j e) = .primary) →
    (∀ e ∈ 𝒞, ∃ u ∈ Icc u₀ t₂, u < H.entry D (j e) ∧ ∃ i ∈ H.cur D u,
      D.r u i (j e) ≤ D.bj (j e) ∧ U / 2 ≤ ‖(D.γ u i).2 - (D.bar u (j e)).2‖ ∧
      ‖(D.γ u i).2 - (D.bar u (j e)).2‖ ≤ 2 * U ∧
      ∀ c : Fin 3, ⌊((D.γ u i).1 c - (u - u₀) * (D.γ u i).2 c) / (a * w)⌋ = e.1 c ∧
        ⌊(D.γ u i).2 c / w⌋ = e.2 c) →
    8 * (Cv * t) ≤ U ∧ ∃ (X V Xd Vd : cp_Lat → ℝ → Pos) (J : Finset ℝ),
      u₀ ∈ J ∧ t₂ ∈ J ∧ (∀ x ∈ J, x ∈ Icc 0 t) ∧
      (∀ e ∈ 𝒞, ∀ a' b' : ℝ, 0 ≤ a' → a' < b' → b' ≤ t → Disjoint (Ioo a' b') (J : Set ℝ) →
        ContDiffOn ℝ 1 (X e) (Icc a' b') ∧ ContDiffOn ℝ 1 (V e) (Icc a' b')) ∧
      (∀ e ∈ 𝒞, Continuous (X e) ∧ Continuous (V e)) ∧
      (∀ u ∈ Ioo 0 t, u ∉ J → ∀ e ∈ 𝒞, HasDerivAt (X e) (Xd e u) u ∧
        HasDerivAt (V e) (Vd e u) u ∧ ‖Vd e u‖ ≤ Cv ∧ 16 * Λ * ‖Xd e u - V e u‖ ≤ U / 8) ∧
      (∀ u ∈ Icc 0 t, ∀ e ∈ 𝒞, U / 4 ≤ ‖w • (mx_pt e).2 - V e u‖ ∧
        ‖X e u‖ ≤ (N : ℝ) ^ (2 * 3)) ∧
      (∀ u ∈ Icc 0 t, ∀ e ∈ 𝒞, ‖w • (mx_pt e).2 - V e u‖ ≤ 8 * U) ∧
      (∀ e ∈ 𝒞, ∀ u ∈ Icc u₀ t₂, u < H.entry D (j e) →
        X e u = (D.γ u (j e)).1 ∧ V e u = (D.bar u (j e)).2) := by
  obtain ⟨C₀, c₀, hC₀, hc₀, m, N₁, hR⟩ := hK m₀ m₁ CR (by linarith)
  obtain ⟨N₂, hNum⟩ := mk_numeric CR hCR
  by_cases hp0 : 0 < pad
  · obtain ⟨N₃, hN₃⟩ := cp_cap_scale (|Cf| + 1) CΛ pad hp0
    refine ⟨|Cf| + 1, by positivity, max (max N₁ N₂) N₃, ?_⟩
    intro f N hN hN2 D hζD hR' H hH n t hP w U Λ u₀ a t₂ hw hwN hU hΛ1 hΛC hu₀ hu₀t₂ ht₂ 𝒞 j hkind hbox
    have hN₁' : N₁ ≤ N := (le_max_left N₁ N₂).trans ((le_max_left (max N₁ N₂) N₃).trans hN)
    have hN₂' : N₂ ≤ N := (le_max_right N₁ N₂).trans ((le_max_left (max N₁ N₂) N₃).trans hN)
    have hN₃' : N₃ ≤ N := (le_max_right (max N₁ N₂) N₃).trans hN
    obtain ⟨hpadS, h8, hcv, hΛS, hCvN, hN3n⟩ := hN₃ N hN₃'
    have hx3 : (3 : ℝ) ≤ N := by exact_mod_cast hN3n
    have hxpos : (0 : ℝ) < N := by linarith
    have hN2r : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have hCv0 : (0 : ℝ) < |Cf| + 1 := by positivity
    have hCvN2 : |Cf| + 1 ≤ (N : ℝ) ^ 2 := hCvN.trans hN2r
    have hL : 0 ≤ logScale N := by
      unfold logScale
      exact Real.log_nonneg (by linarith)
    have hΛ' : Λ ≤ |CΛ| * logScale N := hΛC.trans (mul_le_mul_of_nonneg_right (le_abs_self CΛ) hL)
    have hphys := hR'.physical
    have htf : t ≤ D.tf := hP.1.2.2.1
    have ht0 : 0 ≤ t := hP.1.2.1
    have hpadD : D.tf < pad := lt_of_le_of_lt hphys.range.2 hpadS
    have ht2 : t ≤ 2 * sc eH N := htf.trans hphys.range.2
    have ht1 : t ≤ 1 := by linarith
    obtain ⟨hβ1, hβ2⟩ := hphys.beta
    have hM : 8 / D.ε ^ 2 * t ≤ (N : ℝ) ^ 2 := by
      obtain ⟨-, -, -, hN4, -, -⟩ := hNum N hN₂' hN3n D.β hβ1 hβ2
      have hε : D.ε = coreRadius D.β N := rfl
      rw [hε]
      have hnn : 0 ≤ 8 / coreRadius D.β N ^ 2 := by positivity
      exact (mul_le_mul_of_nonneg_left ht2 hnn).trans hN4
    have hmk := mk_box D hphys hN2 hx3 hR'.box ht0 htf ht1 hM
    have hEC : ∀ x ∈ paddedWindow T pad, ∀ z : Pos, ‖E f x z‖ ≤ |Cf| + 1 := fun x hx z =>
      (cp_cap_E_bound hR'.data hx z).trans (by linarith [le_abs_self Cf, abs_nonneg Cf])
    have hRB := hR f hR'.data N hN₁' hN2 D hphys hR'.m₀_eq hR'.k_low hR'.k_up hR'.ref hR'.force H hH
    have hvel := hRB.velocity
    have h8U : 8 * (( |Cf| + 1) * t) ≤ U := by
      nlinarith [mul_le_mul_of_nonneg_left ht2 hCv0.le]
    obtain ⟨sE, hsE⟩ : ∃ sE : cp_Lat → ℝ, ∀ e, sE e = min t (max 0 (H.entry D (j e))) :=
      ⟨_, fun _ => rfl⟩
    have hsEI : ∀ e, sE e ∈ Icc 0 t := fun e => by
      rw [hsE]; exact ⟨le_min ht0 (le_max_left _ _), min_le_left _ _⟩
    obtain ⟨J, hJdef⟩ : ∃ J : Finset ℝ, J = insert u₀ (insert t₂ (𝒞.image sE)) := ⟨_, rfl⟩
    have hJe : ∀ e ∈ 𝒞, sE e ∈ J := fun e he => by
      rw [hJdef]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ he))
    have hJu : u₀ ∈ J := by rw [hJdef]; exact Finset.mem_insert_self _ _
    have hJt : t₂ ∈ J := by
      rw [hJdef]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hJI : ∀ x ∈ J, x ∈ Icc 0 t := by
      intro x hx
      rw [hJdef] at hx
      rcases Finset.mem_insert.1 hx with h | hx
      · rw [h]; exact ⟨hu₀, hu₀t₂.trans (ht₂.trans (min_le_left _ _))⟩
      rcases Finset.mem_insert.1 hx with h | hx
      · rw [h]; exact ⟨hu₀.trans hu₀t₂, ht₂.trans (min_le_left _ _)⟩
      obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hx
      exact hsEI e
    obtain ⟨Xd, hXd⟩ : ∃ Xd : cp_Lat → ℝ → Pos, ∀ e u, Xd e u =
        if u < sE e then (D.γ u (j e)).2 else (D.bar u (j e)).2 := ⟨_, fun _ _ => rfl⟩
    obtain ⟨Vd, hVd⟩ : ∃ Vd : cp_Lat → ℝ → Pos, ∀ e u, Vd e u = E f (D.t₀ + u) (D.bar u (j e)).1 :=
      ⟨_, fun _ _ => rfl⟩
    -- the witness velocities give the window bounds
    have hwit : ∀ e ∈ 𝒞, ∀ u ∈ Icc 0 t, U / 4 ≤ ‖w • (mx_pt e).2 - cp_cap_Vf D t (j e) u‖ ∧
        ‖w • (mx_pt e).2 - cp_cap_Vf D t (j e) u‖ ≤ 8 * U := by
      intro e he u hu
      obtain ⟨uw, huw, -, i, -, -, hU2, hU2', hfl⟩ := hbox e he
      have huwt : uw ∈ Icc 0 t := ⟨hu₀.trans huw.1, huw.2.trans (ht₂.trans (min_le_left _ _))⟩
      have hfloor := cp_cap_floor_vel hw e (D.γ uw i).2 (fun c => (hfl c).2)
      have hwU : w ≤ U / 8 := by linarith
      have hVw : cp_cap_Vf D t (j e) uw = (D.bar uw (j e)).2 := by
        unfold cp_cap_Vf; rw [cp_cap_clamp_id huwt]
      have hC : ∀ x ∈ Icc 0 t, ‖E f (D.t₀ + x) (D.bar x (j e)).1‖ ≤ |Cf| + 1 := fun x hx =>
        hEC _ (cp_cap_mem_window hphys.start hp0 hpadD ⟨hx.1, hx.2.trans htf⟩) _
      have hlip := cp_cap_Vf_lip D hphys hpadD htf (j e) hC huwt hu
      have hdist : ‖u - uw‖ ≤ t := by
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hu.1, hu.2, huwt.1, huwt.2]
      have hdist2 : (|Cf| + 1) * ‖u - uw‖ ≤ U / 8 := by
        nlinarith [mul_le_mul_of_nonneg_left hdist hCv0.le]
      have h4 : ‖cp_cap_Vf D t (j e) u - (D.bar uw (j e)).2‖ ≤ U / 8 := by
        rw [← hVw]; linarith
      have h3 : ‖w • (mx_pt e).2 - (D.γ uw i).2‖ ≤ U / 8 := by
        rw [norm_sub_rev]; linarith
      exact cp_cap_vel_alg hU2 hU2' h3 h4
    refine ⟨h8U, fun e => cp_cap_Xf D t (sE e) (j e), fun e => cp_cap_Vf D t (j e), Xd, Vd, J,
      hJu, hJt, hJI, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- `C¹` on the intervals avoiding the break points
      intro e he a' b' ha hab hb hdis
      refine ⟨cp_cap_Xf_contDiff D hphys hpadD htf ht0 (j e) ha hab hb ?_,
        cp_cap_Vf_contDiff hR'.data D hphys hpadD htf (j e) ha hab hb⟩
      intro hmem
      exact Set.disjoint_left.1 hdis hmem (Finset.mem_coe.2 (hJe e he))
    · intro e he
      exact ⟨cp_cap_Xf_cont D hphys hpadD htf ht0 (hsEI e) (j e), cp_cap_Vf_cont D hphys hpadD htf ht0 (j e)⟩
    · intro u hu huJ e he
      have hus : u ≠ sE e := by
        intro h
        apply huJ
        rw [h]; exact hJe e he
      have hu' : u ∈ Icc 0 t := ⟨hu.1.le, hu.2.le⟩
      have hVe : cp_cap_Vf D t (j e) u = (D.bar u (j e)).2 := by
        unfold cp_cap_Vf; rw [cp_cap_clamp_id hu']
      have hgd : guard N (D.kind (j e)) = 4 * sc (eD EStar) N := by
        rw [hkind e he]; rfl
      have hxpos' : 0 < sc (eD EStar) N := Real.rpow_pos_of_pos hxpos _
      have hdiff : ‖Xd e u - cp_cap_Vf D t (j e) u‖ ≤ 4 * sc (eD EStar) N := by
        rw [hXd, hVe]
        split_ifs with hlt
        · have hent : u ≤ H.entry D (j e) := by
            by_contra hc
            have h1 : H.entry D (j e) < u := not_le.mp hc
            have h2 : max 0 (H.entry D (j e)) ≤ u := max_le hu.1.le h1.le
            have h3 := hlt
            rw [hsE] at h3
            exact absurd (lt_of_lt_of_le (lt_min_iff.1 h3).2 h2) (lt_irrefl u)
          have := hvel u ⟨hu.1.le, hu.2.le.trans htf⟩ (j e) hent
          rw [hgd] at this
          exact this
        · rw [sub_self, norm_zero]; linarith
      have hΛ0 : 0 ≤ 16 * Λ := by linarith
      have hsc0 : 0 ≤ sc (eD EStar) N := hxpos'.le
      have hkey : 16 * Λ * ‖Xd e u - cp_cap_Vf D t (j e) u‖ ≤ U / 8 := by
        calc 16 * Λ * ‖Xd e u - cp_cap_Vf D t (j e) u‖ ≤ 16 * Λ * (4 * sc (eD EStar) N) :=
              mul_le_mul_of_nonneg_left hdiff hΛ0
          _ = 64 * Λ * sc (eD EStar) N := by ring
          _ ≤ 64 * (|CΛ| * logScale N) * sc (eD EStar) N :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΛ' (by norm_num)) hsc0
          _ = 64 * |CΛ| * logScale N * sc (eD EStar) N := by ring
          _ ≤ sc eW N := hΛS
          _ ≤ U / 8 := by linarith
      rw [hXd, hVd]
      exact ⟨cp_cap_Xf_hasDeriv D hphys hpadD htf hu (j e) hus,
        cp_cap_Vf_hasDeriv D hphys hpadD htf hu (j e),
        hEC _ (cp_cap_mem_window hphys.start hp0 hpadD ⟨hu.1.le, hu.2.le.trans htf⟩) _,
        by rw [hXd] at hkey; exact hkey⟩
    · intro u hu e he
      refine ⟨(hwit e he u hu).1, ?_⟩
      have hbb := cp_cap_bar_box hEC hCv0 hp0 D hphys hpadD hR'.box hCvN2 hx3 htf ht0 ht1 (j e)
      exact cp_cap_Xf_norm D t (sE e) (j e) ht0 (hsEI e) (fun x hx => (hbb x hx).1)
        (fun x hx => (norm_fst_le _).trans (hmk (j e) x hx)) hx3 u
    · intro u hu e he
      exact (hwit e he u hu).2
    · intro e he u hu hlt
      have hu0 : 0 ≤ u := hu₀.trans hu.1
      have hut : u ≤ t := hu.2.trans (ht₂.trans (min_le_left _ _))
      have hus : u ≤ sE e := by
        rw [hsE]; exact le_min hut (le_max_of_le_right hlt.le)
      constructor
      · show cp_cap_Xf D t (sE e) (j e) u = (D.γ u (j e)).1
        unfold cp_cap_Xf
        rw [cp_cap_clamp_id ⟨hu0, hut⟩]
        exact mx_X_before D (sE e) (j e) hus
      · show cp_cap_Vf D t (j e) u = (D.bar u (j e)).2
        unfold cp_cap_Vf
        rw [cp_cap_clamp_id ⟨hu0, hut⟩]
  · exact ⟨1, one_pos, 0, fun f N _ _ D _ hR' => absurd hR'.data.pad_pos hp0⟩

end ChaosF.Proofs
