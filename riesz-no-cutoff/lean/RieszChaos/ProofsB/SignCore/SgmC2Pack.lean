module

public import RieszChaos.ProofsB.SignCore.SgmC0
public import RieszChaos.ProofsB.SignCore.SgmC2W
public import RieszChaos.ProofsB.SignCore.SgmC2Defs

/-! C2.1: the constants of the pack. -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Metric
open scoped ENNReal

/-- C2.1 The constants. -/
theorem sgmc2_pack (D : CutTrial) (h1 : sgm_nbhd D) (h2 : sgm_data D) (h3 : sgm_factor D)
    {r : ℕ} (hr : r ≤ 64) : ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, ∀ κ₁ : ℝ, 0 < κ₁ → ∃ κ ∈ Ioc 0 κ₁,
    ∀ δ₁ : ℝ, 0 < δ₁ → ∃ δ₀ ∈ Ioc 0 δ₁, ∃ δ : ℝ, ∃ N₀ : ℕ, SgmcPack D r n m κ δ δ₀ N₀ := by
  filter_upwards [h2 r hr (r + 2), h3 r hr (r + 2)] with n hn2 hn3
  obtain ⟨m₂, hm₂⟩ := hn2
  obtain ⟨m₃, hm₃⟩ := hn3
  refine ⟨max m₂ m₃, fun κ₁ hκ₁ => ?_⟩
  obtain ⟨κ₀1, hκ₀1, hk1⟩ := h1 r hr
  obtain ⟨κ₀2, hκ₀2, hk2⟩ := hm₂ (max m₂ m₃) (le_max_left _ _)
  obtain ⟨κ₀3, hκ₀3, hk3⟩ := hm₃ (max m₂ m₃) (le_max_right _ _)
  have hκpos : 0 < min κ₁ (min κ₀1 (min κ₀2 κ₀3)) :=
    lt_min hκ₁ (lt_min hκ₀1 (lt_min hκ₀2 hκ₀3))
  have hκ₁le : min κ₁ (min κ₀1 (min κ₀2 κ₀3)) ≤ κ₁ := min_le_left _ _
  have hκ₀1le : min κ₁ (min κ₀1 (min κ₀2 κ₀3)) ≤ κ₀1 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hκ₀2le : min κ₁ (min κ₀1 (min κ₀2 κ₀3)) ≤ κ₀2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκ₀3le : min κ₁ (min κ₀1 (min κ₀2 κ₀3)) ≤ κ₀3 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  set κ : ℝ := min κ₁ (min κ₀1 (min κ₀2 κ₀3)) with hκdef
  refine ⟨κ, ⟨hκpos, hκ₁le⟩, fun δ₁ hδ₁ => ?_⟩
  obtain ⟨d2, hd2pos, hd2⟩ := hk2 κ ⟨hκpos, hκ₀2le⟩
  obtain ⟨d3, hd3pos, hd3⟩ := hk3 κ ⟨hκpos, hκ₀3le⟩
  have hδ₀pos : 0 < min δ₁ (min d2 d3) := lt_min hδ₁ (lt_min hd2pos hd3pos)
  have hδ₀2 : min δ₁ (min d2 d3) ∈ Ioc 0 d2 :=
    ⟨hδ₀pos, (min_le_right _ _).trans (min_le_left _ _)⟩
  have hδ₀3 : min δ₁ (min d2 d3) ∈ Ioc 0 d3 :=
    ⟨hδ₀pos, (min_le_right _ _).trans (min_le_right _ _)⟩
  set δ₀ : ℝ := min δ₁ (min d2 d3) with hδ₀def
  obtain ⟨e2, he2pos, he2⟩ := hd2 δ₀ hδ₀2
  obtain ⟨e3, he3pos, he3⟩ := hd3 δ₀ hδ₀3
  obtain ⟨f1, hf1pos, hf1⟩ := hk1 κ ⟨hκpos, hκ₀1le⟩ δ₀ hδ₀pos
  refine ⟨δ₀, ⟨hδ₀pos, min_le_left _ _⟩, ?_⟩
  have hδpos : 0 < min f1 (min e2 e3) := lt_min hf1pos (lt_min he2pos he3pos)
  have hδ1 : min f1 (min e2 e3) ∈ Ioc 0 f1 :=
    ⟨hδpos, min_le_left _ _⟩
  have hδ2 : min f1 (min e2 e3) ∈ Ioc 0 e2 :=
    ⟨hδpos, (min_le_right _ _).trans (min_le_left _ _)⟩
  have hδ3 : min f1 (min e2 e3) ∈ Ioc 0 e3 :=
    ⟨hδpos, (min_le_right _ _).trans (min_le_right _ _)⟩
  set δ : ℝ := min f1 (min e2 e3) with hδdef
  refine ⟨δ, ?_⟩
  obtain ⟨N₁, hN₁⟩ := hf1 δ hδ1
  obtain ⟨N₂, hsm2, hdat2⟩ := he2 δ hδ2
  obtain ⟨N₃, hfac3⟩ := he3 δ hδ3
  have hI1 : ∀ p : SgmPar D r N₁, ∀ x ∈ sgmU δ δ₀ p,
      SgwEdge (sgmW₀ κ p x) ((p.N : ℝ) ^ (-κ)) :=
    fun p x hx => (hN₁ p x hx).2
  obtain ⟨T, hT⟩ := sgmc2w_weight κ hκpos (max m₂ m₃) δ δ₀ hI1
  have hev : ∀ᶠ N : ℕ in atTop, T ≤ (N : ℝ) ^ κ :=
    ((tendsto_rpow_atTop hκpos).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop T
  obtain ⟨NT, hNT⟩ := Filter.eventually_atTop.1 hev
  have hN₀1 : N₁ ≤ max (max N₁ N₂) (max N₃ NT) :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hN₀2 : N₂ ≤ max (max N₁ N₂) (max N₃ NT) :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hN₀3 : N₃ ≤ max (max N₁ N₂) (max N₃ NT) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hN₀T : NT ≤ max (max N₁ N₂) (max N₃ NT) :=
    (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨hWt, hLe⟩ := hT (max (max N₁ N₂) (max N₃ NT)) hN₀1 (hNT _ hN₀T)
  refine ⟨max (max N₁ N₂) (max N₃ NT), ?_⟩
  exact
    { pos := ⟨hκpos, hδpos, hδ₀pos⟩
      near := fun p x hx => by
        have hq := hN₁ (sgmc2w_restr hN₀1 p) x hx
        exact ⟨hq.1, fun e => ⟨hq.2.nonneg e, hq.2.le_one e⟩⟩
      weight := hWt
      le_one := fun p x hx E => hLe p x hx E
      smooth := fun p => hsm2 (sgmc2w_restr hN₀2 p)
      data := sgmc_data_comp (fun p => sgmc2w_restr hN₀2 p) hdat2
      factor := fun a => sgmc_factor_comp (fun p => sgmc2w_restr hN₀3 p) (hfac3 a) }

end RieszChaos.ProofsB
