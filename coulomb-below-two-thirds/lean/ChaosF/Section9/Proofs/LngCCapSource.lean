module

public import ChaosF.Section3.Proofs.CpCapB
public import ChaosF.Section9.Proofs.LngCCapPath
public import ChaosF.Section9.Proofs.LngCCapSmall
public import ChaosF.Section9.Proofs.LngCShellFloor
public import ChaosF.Section9.Proofs.LngCShell

/-! Clamped trajectories associated to occupied boxes of one long-block slab. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 MeasureTheory Set Classical Filter Topology

theorem lngC_cap_src {T pad Cf cf : ℝ} {N : ℕ} {f : ℝ → Phase → ℝ}
    (D : Block N) (P : Pm) (hR' : Ready P D T pad Cf cf f) (H : Entries N)
    (hx3 : (3 : ℝ) ≤ N) (hCvN2 : |Cf| + 1 ≤ (N : ℝ) ^ 2)
    (hpadD : D.tf < pad) {t : ℝ} (ht0 : 0 ≤ t) (htf : t ≤ D.tf) (ht1 : t ≤ 1)
    (hmk : ∀ i, ∀ x ∈ Icc 0 t, ‖D.γ x i‖ ≤ (N : ℝ) ^ 3)
    (hvel : ∀ u ∈ Icc 0 t, ∀ i, u ≤ entry D H i → ‖(D.γ u i).2 - (D.bar u i).2‖ ≤ 2 * sc xf N)
    {w U u₀ a t₂ : ℝ} (hw : 0 < w) (hwU : w ≤ U / 8)
    (h8U : 8 * ((|Cf| + 1) * t) ≤ U)
    (hsmall : 16 * (100 * logScale N) * (2 * sc xf N) ≤ U / 8)
    (hu₀ : 0 ≤ u₀) (hu₀t₂ : u₀ ≤ t₂) (ht₂ : t₂ ≤ t)
    (𝒞 : Finset cp_Lat) (j : cp_Lat → Fin N)
    (hbox : ∀ e ∈ 𝒞, ∃ u ∈ Icc u₀ t₂, u < entry D H (j e) ∧ ∃ i ∈ cur D H u,
      lngC_ShellContact D U u i (j e) ∧ lngC_floor a w (u-u₀) e (D.γ u i).1 (D.γ u i).2) :
    ∃ (X V Xd Vd : cp_Lat → ℝ → Pos) (J : Finset ℝ),
      u₀ ∈ J ∧ t₂ ∈ J ∧ (∀ x ∈ J, x ∈ Icc 0 t) ∧
      (∀ e ∈ 𝒞, ∀ a' b' : ℝ, 0 ≤ a' → a' < b' → b' ≤ t → Disjoint (Ioo a' b') (J : Set ℝ) →
        ContDiffOn ℝ 1 (X e) (Icc a' b') ∧ ContDiffOn ℝ 1 (V e) (Icc a' b')) ∧
      (∀ e ∈ 𝒞, Continuous (X e) ∧ Continuous (V e)) ∧
      (∀ u ∈ Ioo 0 t, u ∉ J → ∀ e ∈ 𝒞, HasDerivAt (X e) (Xd e u) u ∧
        HasDerivAt (V e) (Vd e u) u ∧ ‖Vd e u‖ ≤ |Cf| + 1 ∧ 16 * (100 * logScale N) * ‖Xd e u - V e u‖ ≤ U / 8) ∧
      (∀ u ∈ Icc 0 t, ∀ e ∈ 𝒞, U / 4 ≤ ‖w • (mx_pt e).2 - V e u‖ ∧
        ‖X e u‖ ≤ (N : ℝ) ^ 6) ∧
      (∀ u ∈ Icc 0 t, ∀ e ∈ 𝒞, ‖w • (mx_pt e).2 - V e u‖ ≤ 8 * U) ∧
      (∀ e ∈ 𝒞, ∀ u ∈ Icc u₀ t₂, u < entry D H (j e) →
        X e u = (D.γ u (j e)).1 ∧ V e u = (D.bar u (j e)).2) ∧
      (∀ u ∈ Icc 0 t, ∀ v ∈ Icc 0 t, ∀ e ∈ 𝒞, ‖V e u - V e v‖ ≤ U / 8) := by
    have hphys := hR'.physical
    have hp0 := hR'.data.pad_pos
    have hxpos : (0 : ℝ) < N := by linarith
    have hCv0 : (0 : ℝ) < |Cf| + 1 := by positivity
    have hL : 0 ≤ logScale N := Real.log_nonneg (by linarith)
    have hEC : ∀ x ∈ paddedWindow T pad, ∀ z : Pos, ‖E f x z‖ ≤ |Cf| + 1 := fun x hx z =>
      (cp_cap_E_bound hR'.data hx z).trans (by linarith [le_abs_self Cf, abs_nonneg Cf])
    have hosc (i : Fin N) (u : ℝ) (hu : u ∈ Icc 0 t) (v : ℝ) (hv : v ∈ Icc 0 t) :
        ‖cp_cap_Vf D t i u - cp_cap_Vf D t i v‖ ≤ U / 8 := by
      have hC : ∀ x ∈ Icc 0 t, ‖E f (D.t₀ + x) (D.bar x i).1‖ ≤ |Cf| + 1 := fun x hx =>
        hEC _ (cp_cap_mem_window hphys.start hp0 hpadD ⟨hx.1, hx.2.trans htf⟩) _
      have hlip := lngC_cap_Vf_lip D hphys hpadD htf i hC hv hu
      have hdist : ‖u - v‖ ≤ t := by
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
      exact hlip.trans ((mul_le_mul_of_nonneg_left hdist hCv0.le).trans (by linarith))
    obtain ⟨sE, hsE⟩ : ∃ sE : cp_Lat → ℝ, ∀ e, sE e = min t (max 0 (entry D H (j e))) :=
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
      · rw [h]; exact ⟨hu₀, hu₀t₂.trans ht₂⟩
      rcases Finset.mem_insert.1 hx with h | hx
      · rw [h]; exact ⟨hu₀.trans hu₀t₂, ht₂⟩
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
      obtain ⟨uw, huw, -, i, -, ⟨-, hU2, hU2'⟩, hfl⟩ := hbox e he
      have huwt : uw ∈ Icc 0 t := ⟨hu₀.trans huw.1, huw.2.trans ht₂⟩
      have hfloor := cp_cap_floor_vel hw e (D.γ uw i).2 (fun c => (hfl c).2)
      have hVw : cp_cap_Vf D t (j e) uw = (D.bar uw (j e)).2 := by
        unfold cp_cap_Vf; rw [cp_cap_clamp_id huwt]
      have h4 : ‖cp_cap_Vf D t (j e) u - (D.bar uw (j e)).2‖ ≤ U / 8 := by
        rw [← hVw]; exact hosc _ _ hu _ huwt
      have h3 : ‖w • (mx_pt e).2 - (D.γ uw i).2‖ ≤ U / 8 := by
        rw [norm_sub_rev]; linarith
      exact cp_cap_vel_alg hU2 hU2' h3 h4
    refine ⟨fun e => cp_cap_Xf D t (sE e) (j e), fun e => cp_cap_Vf D t (j e), Xd, Vd, J,
      hJu, hJt, hJI, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- `C¹` on the intervals avoiding the break points
      intro e he a' b' ha hab hb hdis
      refine ⟨lngC_cap_Xf_contDiff D hphys hpadD htf ht0 (j e) ha hab hb ?_,
        lngC_cap_Vf_contDiff hR'.data D hphys hpadD htf (j e) ha hab hb⟩
      intro hmem
      exact Set.disjoint_left.1 hdis hmem (Finset.mem_coe.2 (hJe e he))
    · intro e he
      exact ⟨lngC_cap_Xf_cont D hphys hpadD htf ht0 (hsEI e) (j e), lngC_cap_Vf_cont D hphys hpadD htf ht0 (j e)⟩
    · intro u hu huJ e he
      have hus : u ≠ sE e := by
        intro h
        apply huJ
        rw [h]; exact hJe e he
      have hu' : u ∈ Icc 0 t := ⟨hu.1.le, hu.2.le⟩
      have hVe : cp_cap_Vf D t (j e) u = (D.bar u (j e)).2 := by
        unfold cp_cap_Vf; rw [cp_cap_clamp_id hu']
      have hxf : 0 < sc xf N := Real.rpow_pos_of_pos hxpos _
      have hdiff : ‖Xd e u - cp_cap_Vf D t (j e) u‖ ≤ 2 * sc xf N := by
        rw [hXd, hVe]
        split_ifs with hlt
        · have hent : u ≤ entry D H (j e) := by
            by_contra hc
            have h1 : entry D H (j e) < u := not_le.mp hc
            have h2 : max 0 (entry D H (j e)) ≤ u := max_le hu.1.le h1.le
            have h3 := hlt
            rw [hsE] at h3
            exact absurd (lt_of_lt_of_le (lt_min_iff.1 h3).2 h2) (lt_irrefl u)
          exact hvel u hu' (j e) hent
        · rw [sub_self, norm_zero]; positivity
      have hkey := (mul_le_mul_of_nonneg_left hdiff (show 0 ≤ 16 * (100 * logScale N) by positivity)).trans hsmall
      rw [hXd, hVd]
      exact ⟨lngC_cap_Xf_hasDeriv D hphys hpadD htf hu (j e) hus,
        lngC_cap_Vf_hasDeriv D hphys hpadD htf hu (j e),
        hEC _ (cp_cap_mem_window hphys.start hp0 hpadD ⟨hu.1.le, hu.2.le.trans htf⟩) _,
        by rw [hXd] at hkey; exact hkey⟩
    · intro u hu e he
      refine ⟨(hwit e he u hu).1, ?_⟩
      have hbb := lngC_cap_bar_box hEC hCv0 hp0 D hphys hpadD hR'.box hCvN2 hx3 htf ht0 ht1 (j e)
      exact cp_cap_Xf_norm D t (sE e) (j e) ht0 (hsEI e) (fun x hx => (hbb x hx).1)
        (fun x hx => (norm_fst_le _).trans (hmk (j e) x hx)) hx3 u
    · intro u hu e he
      exact (hwit e he u hu).2
    · intro e he u hu hlt
      have hu0 : 0 ≤ u := hu₀.trans hu.1
      have hut : u ≤ t := hu.2.trans ht₂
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
    · exact fun u hu v hv e _ => hosc (j e) u hu v hv

end ChaosF.Proofs
