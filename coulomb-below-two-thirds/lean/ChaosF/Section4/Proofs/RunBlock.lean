module

public import ChaosF.Section4.Proofs.RunA
public import ChaosF.Section4.Proofs.RunBlockA
public import ChaosF.Section4.Proofs.RunBlockC
public import ChaosF.Section4.Proofs.RunBlockD

/-! # Part F, Section 4, piece 2: the block tests on the time grid (prefix `run_`, theorem `run_block_piece`) -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal
open ChaosF ChaosF.S3

/-- A restart index of the grid: `l' sc(eH - x eP) ≤ sc eH` forces `l' ≤ N^{K2}`. -/
theorem run_restart_idx {N : ℕ} (hN : 2 ≤ N) (𝒵 : Finset ℝ) {x : ℝ} (hx : x ∈ 𝒵) (l' : ℕ)
    (hrl : (l' : ℝ) * sc (eH - x * eP) N ≤ sc eH N) : l' < ⌈(N : ℝ) ^ runK2 𝒵⌉₊ + 1 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hs1 : 0 < sc (eH - x * eP) N := by unfold sc; exact Real.rpow_pos_of_pos hN0 _
  have hP : 0 < (N : ℝ) ^ (x * eP) := Real.rpow_pos_of_pos hN0 _
  have hsplit : sc eH N = sc (eH - x * eP) N * (N : ℝ) ^ (x * eP) := by
    unfold sc
    rw [← Real.rpow_add hN0]
    congr 1
    ring
  have h2 : (l' : ℝ) * sc (eH - x * eP) N ≤ (N : ℝ) ^ (x * eP) * sc (eH - x * eP) N := by
    rw [mul_comm ((N : ℝ) ^ (x * eP))]
    linarith
  have hl'P : (l' : ℝ) ≤ (N : ℝ) ^ (x * eP) := le_of_mul_le_mul_right h2 hs1
  have habs : (N : ℝ) ^ (x * eP) ≤ (N : ℝ) ^ (|x * eP|) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (le_abs_self _)
  have hK2 : |x * eP| ≤ runK2 𝒵 := by
    unfold runK2
    exact Finset.single_le_sum (f := fun y : ℝ => |y * eP|) (fun y _ => abs_nonneg _) hx
  have hK2' : (N : ℝ) ^ (|x * eP|) ≤ (N : ℝ) ^ runK2 𝒵 :=
    Real.rpow_le_rpow_of_exponent_le hN1 hK2
  have hceil : (l' : ℝ) ≤ ((⌈(N : ℝ) ^ runK2 𝒵⌉₊ : ℕ) : ℝ) :=
    hl'P.trans (habs.trans (hK2'.trans (Nat.le_ceil _)))
  have hle : l' ≤ ⌈(N : ℝ) ^ runK2 𝒵⌉₊ := by exact_mod_cast hceil
  omega

/-- The restart times of the grid are grid points (before the clamping to `T`). -/
theorem run_restart_mem (T : ℝ) (N : ℕ) (𝒵 : Finset ℝ) (l : ℕ) (hl : l < ⌈T / blockLen T N⌉₊ + 1)
    {x : ℝ} (hx : x ∈ 𝒵) (l' : ℕ) (hl' : l' < ⌈(N : ℝ) ^ runK2 𝒵⌉₊ + 1) :
    min T (startOf (blockLen T N) l + (l' : ℝ) * sc (eH - x * eP) N) ∈ runGrid T N 𝒵 := by
  unfold runGrid
  refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨(l, x, l'), ?_, rfl⟩)
  exact Finset.mem_product.2 ⟨Finset.mem_range.2 hl, Finset.mem_product.2 ⟨hx, Finset.mem_range.2 hl'⟩⟩

/-- The block starts of the grid are grid points (before the clamping to `T`). -/
theorem run_start_mem (T : ℝ) (N : ℕ) (𝒵 : Finset ℝ) (l : ℕ) (hl : l < ⌈T / blockLen T N⌉₊ + 1) :
    min T (startOf (blockLen T N) l) ∈ runGrid T N 𝒵 := by
  unfold runGrid
  refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨l, Finset.mem_range.2 hl, rfl⟩)

/-- Every point of the time grid lies in `[0, T]`. -/
theorem run_grid_Icc {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 2 ≤ N) (𝒵 : Finset ℝ) :
    ∀ s ∈ runGrid T N 𝒵, s ∈ Icc 0 T := by
  obtain ⟨hbl, -, -⟩ := run_blockLen_le hT hN
  intro s hs
  unfold runGrid at hs
  rcases Finset.mem_union.1 hs with h | h
  · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 h
    refine ⟨le_min hT.le (by unfold startOf; exact mul_nonneg (Nat.cast_nonneg _) hbl.le), min_le_left _ _⟩
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 h
    have h0 : 0 ≤ startOf (blockLen T N) q.1 := by
      unfold startOf; exact mul_nonneg (Nat.cast_nonneg _) hbl.le
    have h1 : 0 ≤ (q.2.2 : ℝ) * sc (eH - q.2.1 * eP) N :=
      mul_nonneg (Nat.cast_nonneg _) (run_sc_nonneg _ _)
    exact ⟨le_min hT.le (by linarith), min_le_left _ _⟩

/-- Piece 2 (reference and sample tests at the block starts, the omitted set closed under groups). The constants of
`groups_tests_proof` (`hG`, confidence `a + 2`) and of `forest_counts_proof` (`hF`) are hypotheses. -/
theorem run_block_piece (T pad Cf cf a : ℝ) (ha : 0 < a) (m₀ m : ℕ) (K γ γ₀ : ℝ) (hK : 0 < K)
    (hγ : 0 < γ) (hγ4 : γ ≤ 4) (hγ₀ : γ ≤ γ₀)
    (hG : RunGroupsStmt T pad Cf cf (a + 2) m₀) (hF : RunForestStmt T pad Cf cf m m₀ γ₀) :
    ∃ Kk₀ : ℝ, ∃ C₀ : ℝ → ℝ, ∀ Kk CR : ℝ, Kk₀ ≤ Kk → 0 < Kk → Kk ≤ CR → C₀ Kk ≤ CR → 1 ≤ CR →
      ∀ (Ks c₁ Λ₀ : ℝ), 0 < Ks → 0 < c₁ → 0 < Λ₀ → ∀ (𝒦 𝒵 : Finset ℝ), (∀ x ∈ 𝒦, 0 < x ∧ x ≤ 1) → (∀ x ∈ 𝒵, 0 < x) →
      ∃ Cs₀ : ℝ, ∀ Cs : ℝ, Cs₀ ≤ Cs → 0 < Cs →
        ∃ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
          Tested (N := N) E (a + 1) mt fun Z te => ∀ l < nSteps (blockLen E.T N) te, ∃ O : Finset (Fin N),
            GroupClosed E.φ (blk E Z te (Kk * likelihoodScale N) m₀ O l).t₀ ((blk E Z te (Kk * likelihoodScale N) m₀ O l).γ 0) O ∧
            (O.card : ℝ) ≤ γ / 4 * (Kk * likelihoodScale N) ∧
            RefTests (blk E Z te (Kk * likelihoodScale N) m₀ O l).φ (blk E Z te (Kk * likelihoodScale N) m₀ O l).t₀
              (blk E Z te (Kk * likelihoodScale N) m₀ O l).β (Kk * likelihoodScale N)
              ((blk E Z te (Kk * likelihoodScale N) m₀ O l).γ 0) m₀ K CR O ∧
            Entries.SampleTests (blk E Z te (Kk * likelihoodScale N) m₀ O l) m m₀ Ks c₁ (Λ₀ * logScale N ^ m) Cs γ 𝒦 𝒵 := by
  classical
  obtain ⟨Ca, hCa, hGs⟩ := hG
  obtain ⟨Cav₀, hCav₀, hVis⟩ := visit_counts_proof T pad Cf cf (a + 2) (by linarith)
  choose Cg hCg using hGs K
  refine ⟨max 1 (4 * (Ca + m₀ * (Cav₀ + 1)) / γ), fun Kk => if h : 1 ≤ Kk then Cg Kk hK h else 1, ?_⟩
  intro Kk CR hKkK hKk0 hKkCR hC₀CR hCR1 Ks c₁ Λ₀ hKs hc₁ hΛ 𝒦 𝒵 h𝒦 h𝒵
  have hKk1 : 1 ≤ Kk := le_trans (le_max_left _ _) hKkK
  have hKkC : 4 * (Ca + m₀ * (Cav₀ + 1)) / γ ≤ Kk := le_trans (le_max_right _ _) hKkK
  have hC₀ : Cg Kk hK hKk1 ≤ CR := by
    have h : (if h : 1 ≤ Kk then Cg Kk hK h else 1) ≤ CR := hC₀CR
    rw [dif_pos hKk1] at h
    exact h
  obtain ⟨hCgpos, N₀g, hgN⟩ := hCg Kk hK hKk1
  obtain ⟨Cv, hCv, N₀v, hvN⟩ := hVis Ks hKs m
  set δ : ℝ := 1 / (1 + (𝒦.card : ℝ)) with hδdef
  have hδ : 0 < δ := by rw [hδdef]; positivity
  have hcδ : (𝒦.card : ℝ) * δ ≤ 1 := by
    rw [hδdef, mul_one_div, div_le_one (by positivity)]
    linarith
  have hLs := fun κ (hκ : κ ∈ 𝒦) => list_counts_small T pad Cf cf (a + 2) δ (by linarith) hδ Ks κ c₁ hKs
    (h𝒦 κ hκ).1 (h𝒦 κ hκ).2 hc₁ m m₀
  choose! Cl hClpos hCl using hLs
  choose! N₀l hN₀l using hCl
  obtain ⟨Cf₀, hCf₀, N₀f, hFN⟩ := hF (a + 2) Ks Kk Λ₀ (by linarith) hKs hKk1 hΛ
  obtain ⟨Co, hCo, N₀o, hON⟩ := one_list_counts_proof T pad Cf cf (a + 2) Ks Kk (by linarith) hKs hKk1 m
  have hSpos : 0 ≤ ∑ κ ∈ 𝒦, Cl κ := Finset.sum_nonneg (fun κ hκ => (hClpos κ hκ).le)
  have hClle : ∀ κ ∈ 𝒦, Cl κ ≤ ∑ κ ∈ 𝒦, Cl κ := fun κ hκ =>
    Finset.single_le_sum (f := Cl) (fun κ' hκ' => (hClpos κ' hκ').le) hκ
  have hNlle : ∀ κ ∈ 𝒦, N₀l κ ≤ ∑ κ ∈ 𝒦, N₀l κ := fun κ hκ =>
    Finset.single_le_sum (f := N₀l) (fun _ _ => Nat.zero_le _) hκ
  refine ⟨Cv + (1 + ∑ κ ∈ 𝒦, Cl κ) + Cf₀ + Co, fun Cs hCs hCspos => ?_⟩
  have hCvCs : Cv ≤ Cs := by linarith
  have hClCs : ∀ κ ∈ 𝒦, Cl κ ≤ Cs := fun κ hκ => by linarith [hClle κ hκ]
  have hCfCs : Cf₀ ≤ Cs := by linarith
  have hCoCs : Co ≤ Cs := by linarith
  rcases lt_or_ge 0 T with hTp | hTp
  swap
  · exact ⟨0, 0, fun E hE hTE N _ _ => absurd (hTE ▸ hE.data.T_pos) (not_lt.2 hTp)⟩
  obtain ⟨mt, N₁g, hcardG⟩ := run_grid_card T hTp 𝒵
  obtain ⟨N₁e, hexpN⟩ := run_exp_large (4 + (𝒦.card : ℝ))
  refine ⟨mt, max (max (max N₀g N₀v) (max N₀f N₀o)) (max (∑ κ ∈ 𝒦, N₀l κ) (max N₁e N₁g)),
    fun E hE hTE N hN hN2 => ?_⟩
  subst hTE
  have hNg : N₀g ≤ N := by omega
  have hNv : N₀v ≤ N := by omega
  have hNf : N₀f ≤ N := by omega
  have hNo : N₀o ≤ N := by omega
  have hNl : ∀ κ ∈ 𝒦, N₀l κ ≤ N := fun κ hκ => by
    have := hNlle κ hκ
    omega
  have hNe : N₁e ≤ N := by omega
  have hNgrid : N₁g ≤ N := by omega
  have hdata : ChaosData E.T pad Cf cf E.f := hE.data
  have hflow : ReferenceFlow E.T pad E.f E.φ := hE.flow
  have hβ : BetaRange E.β := hE.beta
  have hT0 : 0 < E.T := hE.data.T_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hL0 : 0 ≤ likelihoodScale N := by unfold likelihoodScale; positivity
  have hp : 0 < likelihoodScale N := by unfold likelihoodScale; positivity
  have hkk : 0 < Kk * likelihoodScale N := mul_pos hKk0 hp
  have hk1 : likelihoodScale N ≤ Kk * likelihoodScale N := le_mul_of_one_le_left hL0 hKk1
  have hk2 : Kk * likelihoodScale N ≤ Kk * likelihoodScale N := le_refl _
  have hexp : 4 + (𝒦.card : ℝ) ≤ Real.exp (likelihoodScale N) := hexpN N hNe
  -- the sample tests of the time `t₀`, with the constants of the block
  have hg : ∀ t₀ ∈ Icc 0 E.T, ∃ G : Set (Config N), SampleGood (a + 2) 1 (productLaw E.f t₀ N) G ∧ ∀ Z ∈ G,
      ∃ O : Finset (Fin N), (O.card : ℝ) ≤ Ca * likelihoodScale N ∧ GroupClosed E.φ t₀ Z O ∧
        ∀ O' : Finset (Fin N), O ⊆ O' → GroupClosed E.φ t₀ Z O' →
          RefTests E.φ t₀ E.β (Kk * likelihoodScale N) Z m₀ K CR O' := by
    intro t₀ ht
    obtain ⟨G, hG1, hG2⟩ := hgN E.β hβ E.f hdata E.φ hflow N hNg hN2 t₀ ht (Kk * likelihoodScale N) hk1 hk2
    refine ⟨G, hG1, fun Z hZ => ?_⟩
    obtain ⟨O, hO1, hO2, hO3⟩ := hG2 Z hZ
    exact ⟨O, hO1, hO2, fun O' h1 h2 =>
      run_refTests_C (hO3 O' h1 h2) (run_logScale_nonneg N (by omega)) hCgpos hC₀⟩
  have hv : ∀ t₀ ∈ Icc 0 E.T, ∃ G : Set (Config N), SampleGood (a + 2) 1 (productLaw E.f t₀ N) G ∧ ∀ Z ∈ G,
      ∃ O : Finset (Fin N), (O.card : ℝ) ≤ Cav₀ * likelihoodScale N ∧ VisitOK E.φ t₀ Z O m Ks Cs := by
    intro t₀ ht
    obtain ⟨G, hG1, hG2⟩ := hvN E.f hdata E.φ hflow N hNv hN2 t₀ ht
    refine ⟨G, hG1, fun Z hZ => ?_⟩
    obtain ⟨O, hO1, hO2⟩ := hG2 Z hZ
    exact ⟨O, hO1, run_visitOK_C hO2 hCv hCvCs⟩
  have hl : ∀ κ ∈ 𝒦, ∀ t₀ ∈ Icc 0 E.T, ∃ G : Set (Config N), SampleGood (a + 2) 1 (productLaw E.f t₀ N) G ∧ ∀ Z ∈ G,
      ∃ O : Finset (Fin N), (O.card : ℝ) ≤ δ * likelihoodScale N ∧ ListOK E.φ t₀ Z O m m₀ Ks κ c₁ Cs := by
    intro κ hκ t₀ ht
    obtain ⟨G, hG1, hG2⟩ := hN₀l κ hκ E.f hdata E.φ hflow N (hNl κ hκ) hN2 t₀ ht
    refine ⟨G, hG1, fun Z hZ => ?_⟩
    obtain ⟨O, hO1, hO2⟩ := hG2 Z hZ
    exact ⟨O, hO1, run_listOK_C hO2 (hClpos κ hκ) (hClCs κ hκ)⟩
  have hf : ∀ t₀ ∈ Icc 0 E.T, ∃ G : Set (Config N), SampleGood (a + 2) 1 (productLaw E.f t₀ N) G ∧ ∀ Z ∈ G,
      ForestOK₁ E.φ t₀ E.β (Kk * likelihoodScale N) Z m m₀ Ks (Λ₀ * logScale N ^ m) Cs ∧
        ForestOK₂ E.φ t₀ E.β (Kk * likelihoodScale N) Z m m₀ Ks (Λ₀ * logScale N ^ m) γ₀ := by
    intro t₀ ht
    obtain ⟨G, hG1, hG2⟩ := hFN E.β hβ E.f hdata E.φ hflow N hNf hN2 t₀ ht (Kk * likelihoodScale N) hk1 hk2
    refine ⟨G, hG1, fun Z hZ => ?_⟩
    obtain ⟨h1, h2⟩ := hG2 Z hZ
    exact ⟨run_forest1_C h1 hkk.le hCf₀ hCfCs, h2⟩
  have ho : ∀ t₀ ∈ Icc 0 E.T, ∃ G : Set (Config N), SampleGood (a + 2) 1 (productLaw E.f t₀ N) G ∧ ∀ Z ∈ G,
      OneListOK E.φ t₀ (Kk * likelihoodScale N) Z m Ks Cs := by
    intro t₀ ht
    obtain ⟨G, hG1, hG2⟩ := hON E.f hdata E.φ hflow N hNo hN2 t₀ ht (Kk * likelihoodScale N) hk1 hk2
    refine ⟨G, hG1, fun Z hZ => ?_⟩
    exact run_onelist_C (hG2 Z hZ) hCo hCoCs
  have hTG := run_time_good (N := N) E.f E.φ E.β E.T a Ca Cav₀ δ Cs (Λ₀ * logScale N ^ m) γ₀ Ks K
    (Kk * likelihoodScale N) CR c₁ m₀ m 𝒦 hexp hg hv hl hf ho
  choose! Gt hGt using hTG
  refine ⟨runGrid E.T N 𝒵, Gt, hcardG N hNgrid hN2, fun s hs => ?_, fun te hte Z _ hGZ l hl => ?_⟩
  · have hI := run_grid_Icc hT0 hN2 𝒵 s hs
    exact ⟨hI, (hGt s hI).1⟩
  have hteT : te ≤ E.T := by
    obtain ⟨j, hj⟩ := hte
    rw [hj]
    exact min_le_left _ _
  obtain ⟨hblpos, hblle, -⟩ := run_blockLen_le hT0 hN2
  have hls : (l : ℝ) * blockLen E.T N < te := by
    unfold nSteps at hl
    exact (lt_div_iff₀ hblpos).1 (Nat.lt_ceil.1 hl)
  have hlc : l < ⌈E.T / blockLen E.T N⌉₊ + 1 := by
    have h1 : (l : ℝ) < E.T / blockLen E.T N := (lt_div_iff₀ hblpos).2 (by linarith)
    have h2 : (l : ℝ) < ((⌈E.T / blockLen E.T N⌉₊ : ℕ) : ℝ) := h1.trans_le (Nat.le_ceil _)
    have h3 : l < ⌈E.T / blockLen E.T N⌉₊ := by exact_mod_cast h2
    omega
  set s0 : ℝ := startOf (blockLen E.T N) l with hs0def
  have hs0 : 0 ≤ s0 := by
    rw [hs0def]
    unfold startOf
    exact mul_nonneg (Nat.cast_nonneg _) hblpos.le
  have hs0te : s0 ≤ te := by
    rw [hs0def]
    unfold startOf
    linarith
  have hIs0 : s0 ∈ Icc 0 E.T := ⟨hs0, hs0te.trans hteT⟩
  have hm0 : min E.T s0 = s0 := min_eq_right (hs0te.trans hteT)
  have hmem0 : min E.T s0 ∈ runGrid E.T N 𝒵 := run_start_mem E.T N 𝒵 l hlc
  have hZ0 : Z s0 ∈ Gt s0 := by
    have h := hGZ (min E.T s0) hmem0 (by rw [hm0]; exact hs0te)
    rw [hm0] at h
    exact h
  obtain ⟨hPg, hPv, hPl, hPf1, hPf2, hPo⟩ := (hGt s0 hIs0).2 (Z s0) hZ0
  obtain ⟨Og, hOg1, hOg2, hOg3⟩ := hPg
  obtain ⟨Ov, hOv1, hOv2⟩ := hPv
  choose! Ok hOk using hPl
  obtain ⟨Ak, hAk1, hAk2⟩ := run_choose_union 𝒦 (fun κ O => ListOK E.φ s0 (Z s0) O m m₀ Ks κ c₁ Cs)
    (δ * likelihoodScale N) (fun κ hκ => ⟨Ok κ, (hOk κ hκ).2, (hOk κ hκ).1⟩)
  have hAkL : (Ak.card : ℝ) ≤ likelihoodScale N := by
    have h1 : (𝒦.card : ℝ) * (δ * likelihoodScale N) = (𝒦.card : ℝ) * δ * likelihoodScale N := by ring
    have h2 := mul_le_mul_of_nonneg_right hcδ hL0
    linarith
  have hAv : ((Ak ∪ Ov).card : ℝ) ≤ (1 + Cav₀) * likelihoodScale N := by
    have h1 : ((Ak ∪ Ov).card : ℝ) ≤ (Ak.card : ℝ) + (Ov.card : ℝ) := by
      exact_mod_cast Finset.card_union_le Ak Ov
    have e : (1 + Cav₀) * likelihoodScale N = likelihoodScale N + Cav₀ * likelihoodScale N := by ring
    linarith
  have hsz : ∀ i ∉ Og, (group E.φ s0 (Z s0) i).card ≤ m₀ := fun i hi =>
    (hOg3 Og subset_rfl hOg2).size i hi
  obtain ⟨O, hOgO, hAO, hOc, hOcard⟩ := run_closure E.φ s0 (Z s0) m₀ Og (Ak ∪ Ov) hOg2 hsz
  have hcardO : (O.card : ℝ) ≤ γ / 4 * (Kk * likelihoodScale N) := by
    have hm0' : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
    have h1 := mul_le_mul_of_nonneg_left hAv hm0'
    have hX : 4 * (Ca + m₀ * (Cav₀ + 1)) ≤ γ * Kk := by
      have := (div_le_iff₀ hγ).1 hKkC
      linarith [mul_comm Kk γ]
    have h2 : (O.card : ℝ) ≤ (Ca + m₀ * (Cav₀ + 1)) * likelihoodScale N := by
      have e : (Ca + m₀ * (Cav₀ + 1)) * likelihoodScale N
          = Ca * likelihoodScale N + m₀ * ((1 + Cav₀) * likelihoodScale N) := by ring
      rw [e]
      linarith
    have h3 := mul_le_mul_of_nonneg_right hX hL0
    have e2 : γ / 4 * (Kk * likelihoodScale N) = (γ * Kk * likelihoodScale N) / 4 := by ring
    have e3 : (4 * (Ca + m₀ * (Cav₀ + 1))) * likelihoodScale N
        = 4 * ((Ca + m₀ * (Cav₀ + 1)) * likelihoodScale N) := by ring
    rw [e2]
    linarith
  have hγ0 : ∀ (k : ℝ) (O' : Finset (Fin N)), (blk E Z te k m₀ O' l).γ 0 = Z s0 := by
    intro k O'
    show Z (startOf (blockLen E.T N) l + 0) = Z s0
    rw [add_zero]
  refine ⟨O, ?_, hcardO, ?_, ?_⟩
  · rw [hγ0]
    exact hOc
  · rw [hγ0]
    exact hOg3 O hOgO hOc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hγ0]
    exact run_visitOK_mono hOv2 ((Finset.subset_union_right).trans hAO)
  · rw [hγ0]
    intro κ hκ
    obtain ⟨Ok', hOksub, hOk'⟩ := hAk2 κ hκ
    exact run_listOK_mono hOk' (hOksub.trans ((Finset.subset_union_left).trans hAO))
  · rw [hγ0]
    exact hPf1
  · rw [hγ0]
    exact run_forestOK₂_mono hPf2 hkk.le hγ₀
  · intro x hx l' hltf
    have hdef : (blk E Z te (Kk * likelihoodScale N) m₀ O l).tf
        = min (((l : ℝ) + 1) * blockLen E.T N) te - s0 := rfl
    have htf : (blk E Z te (Kk * likelihoodScale N) m₀ O l).tf ≤ blockLen E.T N := by
      have h1 := min_le_left (((l : ℝ) + 1) * blockLen E.T N) te
      have e : (((l : ℝ) + 1) * blockLen E.T N) - s0 = blockLen E.T N := by
        rw [hs0def]
        unfold startOf
        ring
      rw [hdef]
      linarith
    have hrl : (l' : ℝ) * sc (eH - x * eP) N ≤ sc eH N := le_trans hltf (le_trans htf hblle)
    have hsrte : s0 + (l' : ℝ) * sc (eH - x * eP) N ≤ te := by
      have h1 : (blk E Z te (Kk * likelihoodScale N) m₀ O l).tf
          = min (((l : ℝ) + 1) * blockLen E.T N) te - s0 := rfl
      have h2 := min_le_right (((l : ℝ) + 1) * blockLen E.T N) te
      linarith
    have hsrT : s0 + (l' : ℝ) * sc (eH - x * eP) N ≤ E.T := hsrte.trans hteT
    have hsr0 : 0 ≤ s0 + (l' : ℝ) * sc (eH - x * eP) N := by
      have h1 : 0 ≤ (l' : ℝ) * sc (eH - x * eP) N := mul_nonneg (Nat.cast_nonneg _) (run_sc_nonneg _ _)
      linarith
    have hIr : s0 + (l' : ℝ) * sc (eH - x * eP) N ∈ Icc 0 E.T := ⟨hsr0, hsrT⟩
    have hmemr : min E.T (s0 + (l' : ℝ) * sc (eH - x * eP) N) ∈ runGrid E.T N 𝒵 :=
      run_restart_mem E.T N 𝒵 l hlc hx l' (run_restart_idx hN2 𝒵 hx l' hrl)
    have hmr : min E.T (s0 + (l' : ℝ) * sc (eH - x * eP) N) = s0 + (l' : ℝ) * sc (eH - x * eP) N :=
      min_eq_right hsrT
    have hZr := hGZ _ hmemr (by rw [hmr]; exact hsrte)
    rw [hmr] at hZr
    exact ((hGt _ hIr).2 _ hZr).2.2.2.2.2

end ChaosF.Proofs

end
