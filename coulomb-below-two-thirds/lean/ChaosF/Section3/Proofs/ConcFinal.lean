module

public import ChaosF.Section3.Proofs.ConcCore

/-! # Part F, Section 3: `block_conclusion` from the open statements (prefix `cc_`) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

/-- The statement of `sparse_and_marked` (Mixed.lean, L2000-2097), with its quantifiers. -/
def SparseMarkedStmt : Prop := ∀ (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ mf : ℕ) (K CR : ℝ), RegK T pad Cf cf K → 1 ≤ CR → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ,
  ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f →
    ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t →
      Sparse.sparseSum D.ζ D.par (H.before D n) (H.entry D) D.γ t (logScale N ^ mf * D.par.Rflat N) ≤ (N : ℝ) ^ (-c) * D.k ∧
      ((Finset.univ.filter fun j => H.Marked D n t j ∧ j ∉ D.O).card : ℝ) ≤ (N : ℝ) ^ (-c) * D.k

/-- The statement of `reach_bound` (Mixed.lean, L2781-2873), with its quantifiers. -/
def ReachStmt : Prop := ∀ (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ), ∃ m : ℕ, ∀ K CR : ℝ, RegK T pad Cf cf K → 1 ≤ CR → ∃ Ks c₁ Λ₀ : ℝ, 0 < Ks ∧ 0 < c₁ ∧ 0 < Λ₀ ∧
  ∃ 𝒦 : Finset ℝ, (∀ x ∈ 𝒦, 0 < x ∧ x ≤ 1) ∧ ∀ Cs γ : ℝ, 0 < Cs → 0 < γ → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ m' N₀ : ℕ,
    ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f →
      Entries.SampleTests D m m₀ Ks c₁ (Λ₀ * logScale N ^ m) Cs γ 𝒦 ∅ →
      ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t →
        (∀ g, IsLevel N g → ((H.reach D t g).card : ℝ) ≤ C * logScale N ^ m' * D.k * sc (max (2 * cStar - g) 0 * eP) N) ∧
        H.Y D t ≤ C * logScale N ^ m' * D.k * sc (eD EStar) N ∧ H.Y D t ≤ (N : ℝ) ^ (-c) * D.k * min (sc eH N) (sc eds N)

/-- The statement of `push_entries` (Mixed.lean, L2838-2860, L3074-3082), with its quantifiers. -/
def PushStmt : Prop := ∀ (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ), ∃ m : ℕ, ∀ K CR : ℝ, RegK T pad Cf cf K → 1 ≤ CR → ∃ Ks c₁ Λ₀ : ℝ, 0 < Ks ∧ 0 < c₁ ∧ 0 < Λ₀ ∧
  ∃ 𝒦 : Finset ℝ, (∀ x ∈ 𝒦, 0 < x ∧ x ≤ 1) ∧ ∃ 𝒵 : Finset ℝ, (∀ x ∈ 𝒵, 0 < x) ∧ ∀ Cs γ : ℝ, 0 < Cs → 0 < γ → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ,
    ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f →
      Entries.SampleTests D m m₀ Ks c₁ (Λ₀ * logScale N ^ m) Cs γ 𝒦 𝒵 →
      ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t →
        ∃ (Ex : Finset (Fin N)) (Aux : Finset Pos) (lists : ℕ → Finset VisitTest), (Ex.card : ℝ) ≤ (N : ℝ) ^ (-c) * D.k ∧
          (Aux.card : ℝ) ≤ (N : ℝ) ^ (-c) * D.k ∧ (∀ v ∈ Aux, ‖v‖ ≤ (N : ℝ) ^ m) ∧
          ForestLists N D.β D.k m Ks (Λ₀ * logScale N ^ m) lists ∧
          ∀ i < H.len, i ≤ n → H.time i ≤ t → H.ByPush D i → D.grp (H.rep i) ⊆ Ex ∨
            ∃ l v, Qualifies D.φ D.t₀ (D.γ 0) EStar Ks (lists l) (D.grp (H.rep i)) v ∧ (v ∈ Aux ∨ ∃ j ∈ H.before D i, v = (D.γ 0 j).2)

/-- The statement of `encounter_entries` (Mixed.lean, L3083-3118). -/
def EncounterStmt : Prop := ∀ (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR : ℝ), RegK T pad Cf cf K → 1 ≤ CR → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ,
  ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f →
    ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t →
      ((H.enteredBy D (H.ByEncounter D) n).card : ℝ) ≤ (N : ℝ) ^ (-c) * D.k

lemma cc_pow_eventually (a A : ℝ) (ha : 0 < a) : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → A ≤ (N : ℝ) ^ a := by
  have h := (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 (h.eventually_ge_atTop A)
  exact ⟨N₁, fun N hN => hN₁ N hN⟩

lemma cc_small_neg (c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ) : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → (N : ℝ) ^ (-c) ≤ δ := by
  obtain ⟨N₁, hN₁⟩ := cc_pow_eventually c δ⁻¹ hc
  refine ⟨N₁, fun N hN => ?_⟩
  rw [Real.rpow_neg (Nat.cast_nonneg N)]
  exact inv_le_of_inv_le₀ hδ (hN₁ N hN)

lemma cc_rpow_neg_mono {N : ℕ} (hN : 1 ≤ N) {c c' : ℝ} (h : c ≤ c') : (N : ℝ) ^ (-c') ≤ (N : ℝ) ^ (-c) :=
  cc_rpow_le_of_le (cc_one_le N hN) (by linarith)

lemma cc_logScale_one {N : ℕ} (hN : 2 ≤ N) : 1 ≤ logScale N := by
  unfold logScale RepulsiveChaos.logScale
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.le_log_iff_exp_le (by positivity)]
  linarith [Real.exp_one_lt_d9]

lemma cc_FL_U {N : ℕ} {β k : ℝ} {m : ℕ} {K Λ : ℝ} {lists : ℕ → Finset VisitTest}
    (h : ForestLists N β k m K Λ lists) (l : ℕ) : ∀ τ ∈ lists l, 0 ≤ τ.U := by
  intro τ hτ
  have := ((h l).1 τ hτ).speed
  rw [this]
  exact cc_U2_nonneg _ _ _

lemma cc_push_block {N : ℕ} (D : Block N) (H : Entries N) (hN : 1 ≤ N) (hk : 0 ≤ D.k) {m_p m : ℕ} {Ks_p Ks Λp Λ ε_p ε : ℝ}
    (hm : m_p ≤ m) (hK : Ks_p ≤ Ks) (hΛ : Λp ≤ Λ) (hε : ε_p ≤ ε) {n : ℕ} {t : ℝ}
    (h : ∃ (Ex : Finset (Fin N)) (Aux : Finset Pos) (lists : ℕ → Finset VisitTest), (Ex.card : ℝ) ≤ ε_p * D.k ∧
      (Aux.card : ℝ) ≤ ε_p * D.k ∧ (∀ v ∈ Aux, ‖v‖ ≤ (N : ℝ) ^ m_p) ∧ ForestLists N D.β D.k m_p Ks_p Λp lists ∧
      ∀ i < H.len, i ≤ n → H.time i ≤ t → H.ByPush D i → D.grp (H.rep i) ⊆ Ex ∨
        ∃ l v, Qualifies D.φ D.t₀ (D.γ 0) EStar Ks_p (lists l) (D.grp (H.rep i)) v ∧ (v ∈ Aux ∨ ∃ j ∈ H.before D i, v = (D.γ 0 j).2)) :
    ∃ (Ex : Finset (Fin N)) (Aux : Finset Pos) (lists : ℕ → Finset VisitTest), (Ex.card : ℝ) ≤ ε * D.k ∧
      (Aux.card : ℝ) ≤ ε * D.k ∧ (∀ v ∈ Aux, ‖v‖ ≤ (N : ℝ) ^ m) ∧ ForestLists N D.β D.k m Ks Λ lists ∧
      ∀ i < H.len, i ≤ n → H.time i ≤ t → H.ByPush D i → D.grp (H.rep i) ⊆ Ex ∨
        ∃ l v, Qualifies D.φ D.t₀ (D.γ 0) EStar Ks (lists l) (D.grp (H.rep i)) v ∧ (v ∈ Aux ∨ ∃ j ∈ H.before D i, v = (D.γ 0 j).2) := by
  obtain ⟨Ex, Aux, lists, h1, h2, h3, h4, h5⟩ := h
  refine ⟨Ex, Aux, lists, h1.trans (mul_le_mul_of_nonneg_right hε hk), h2.trans (mul_le_mul_of_nonneg_right hε hk),
    fun v hv => (h3 v hv).trans (cc_npow_le_of_le (cc_one_le N hN) hm),
    cc_ForestLists_mono D.β hN hm hK hΛ hk h4, fun i hi hi2 ht hP => ?_⟩
  rcases h5 i hi hi2 ht hP with hs | ⟨l, v, hQ, hv⟩
  · exact Or.inl hs
  · exact Or.inr ⟨l, v, cc_Qualifies_mono D.φ D.t₀ hK (cc_FL_U h4 l) hQ, hv⟩

/-- **`block_conclusion` from the open statements** (Mixed.lean, L3119-3146). The hypothesis `γ ≤ 4` is needed: it makes `|O| ≤ γk/4` give `|O| ≤ k`,
which the induction starts from (`card (before 0) = |O|`); see the report. -/
theorem block_conclusion_of (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (hS : SparseMarkedStmt) (hR : ReachStmt)
    (hP : PushStmt) (hE : EncounterStmt) :
    ∃ m : ℕ, ∀ K CR : ℝ, RegK T pad Cf cf K → 1 ≤ CR → ∃ Ks c₁ Λ₀ : ℝ, 0 < Ks ∧ 0 < c₁ ∧ 0 < Λ₀ ∧ ∃ 𝒦 : Finset ℝ, (∀ x ∈ 𝒦, 0 < x ∧ x ≤ 1) ∧
      ∃ 𝒵 : Finset ℝ, (∀ x ∈ 𝒵, 0 < x) ∧ ∀ Cs γ : ℝ, 0 < Cs → 0 < γ → γ ≤ 4 → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ,
      ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f →
        Entries.SampleTests D m m₀ Ks c₁ (Λ₀ * logScale N ^ m) Cs γ 𝒦 𝒵 → (D.O.card : ℝ) ≤ γ / 4 * D.k →
        ∀ H : Entries N, H.IsHistory D →
          ((H.before D H.len).card : ℝ) ≤ D.k ∧ H.Y D D.tf ≤ (N : ℝ) ^ (-c) * D.k * min (sc eH N) (sc eds N) := by
  obtain ⟨m_r, hr⟩ := hR ζ hζ T pad Cf cf m₀ m₁
  obtain ⟨m_p, hp⟩ := hP ζ hζ T pad Cf cf m₀ m₁
  refine ⟨max m_r m_p, fun K CR hK hCR => ?_⟩
  obtain ⟨Ks_r, c₁_r, Λ_r, hKs_r, hc₁_r, hΛ_r, 𝒦_r, h𝒦_r, hreach⟩ := hr K CR hK hCR
  obtain ⟨Ks_p, c₁_p, Λ_p, hKs_p, hc₁_p, hΛ_p, 𝒦_p, h𝒦_p, 𝒵_p, h𝒵_p, hpush⟩ := hp K CR hK hCR
  refine ⟨max Ks_r Ks_p, min c₁_r c₁_p, max Λ_r Λ_p, lt_max_of_lt_left hKs_r, lt_min hc₁_r hc₁_p,
    lt_max_of_lt_left hΛ_r, 𝒦_r ∪ 𝒦_p, fun x hx => (Finset.mem_union.1 hx).elim (h𝒦_r x) (h𝒦_p x), 𝒵_p, h𝒵_p, ?_⟩
  intro Cs γ hCs hγ hγ4
  obtain ⟨C_r, c_r, hC_r, hc_r, m'_r, N₀_r, hreachN⟩ := hreach Cs γ hCs hγ
  obtain ⟨c_p, hc_p, N₀_p, hpushN⟩ := hpush Cs γ hCs hγ
  obtain ⟨c_s, hc_s, N₀_s, hsN⟩ := hS ζ hζ T pad Cf cf m₀ m₁ 1 K CR hK hCR
  obtain ⟨c_e, hc_e, N₀_e, hEN⟩ := hE ζ hζ T pad Cf cf m₀ m₁ K CR hK hCR
  set c := min (min c_r c_p) (min c_s c_e) with hcdef
  have hc : 0 < c := lt_min (lt_min hc_r hc_p) (lt_min hc_s hc_e)
  have hcr : c ≤ c_r := (min_le_left _ _).trans (min_le_left _ _)
  have hcp : c ≤ c_p := (min_le_left _ _).trans (min_le_right _ _)
  have hcs : c ≤ c_s := (min_le_right _ _).trans (min_le_left _ _)
  have hce : c ≤ c_e := (min_le_right _ _).trans (min_le_right _ _)
  have hδ : 0 < 3 / 4 * γ / ((m₀ : ℝ) + 3) := by positivity
  obtain ⟨N₁s, hN₁s⟩ := cc_small_neg c _ hc hδ
  obtain ⟨N₁k, hN₁k⟩ := cc_pow_eventually (100315 * eta) (2 * (m₀ : ℝ)) (by norm_num [eta])
  refine ⟨c, hc, max (max (max N₀_r N₀_p) (max N₀_s N₀_e)) (max (max N₁s N₁k) 2), fun f N hN hN2 D hz hD hTB hO H hH => ?_⟩
  have hNr : N₀_r ≤ N := by omega
  have hNp : N₀_p ≤ N := by omega
  have hNs : N₀_s ≤ N := by omega
  have hNe : N₀_e ≤ N := by omega
  have hNs' : N₁s ≤ N := by omega
  have hNk : N₁k ≤ N := by omega
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN1' : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hN1nat : 1 ≤ N := by omega
  -- the parameters of the block
  have hkL : likelihoodScale N ≤ D.k := hD.k_low
  have hlikpos : 0 < likelihoodScale N := by unfold likelihoodScale; positivity
  have hk0 : 0 < D.k := lt_of_lt_of_le hlikpos hkL
  have hk2 : 2 * (m₀ : ℝ) ≤ D.k := by
    have h1 : 2 * (m₀ : ℝ) ≤ (N : ℝ) ^ (100315 * eta) := hN₁k N hNk
    have h2 : likelihoodScale N = (N : ℝ) ^ (100315 * eta) := rfl
    linarith
  have hεlt : (N : ℝ) ^ (-c) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hN1' (by linarith)
  have hsmall : ((m₀ : ℝ) + 3) * (N : ℝ) ^ (-c) ≤ 3 / 4 * γ := by
    have h1 : (N : ℝ) ^ (-c) ≤ 3 / 4 * γ / ((m₀ : ℝ) + 3) := hN₁s N hNs'
    have h2 : ((m₀ : ℝ) + 3) * (3 / 4 * γ / ((m₀ : ℝ) + 3)) = 3 / 4 * γ := by
      field_simp
    calc ((m₀ : ℝ) + 3) * (N : ℝ) ^ (-c) ≤ ((m₀ : ℝ) + 3) * (3 / 4 * γ / ((m₀ : ℝ) + 3)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 3 / 4 * γ := h2
  -- monotonicity of the tests to the common parameters
  have hm_r : m_r ≤ max m_r m_p := le_max_left _ _
  have hm_p : m_p ≤ max m_r m_p := le_max_right _ _
  have hK_r : Ks_r ≤ max Ks_r Ks_p := le_max_left _ _
  have hK_p : Ks_p ≤ max Ks_r Ks_p := le_max_right _ _
  have hc_r' : min c₁_r c₁_p ≤ c₁_r := min_le_left _ _
  have hc_p' : min c₁_r c₁_p ≤ c₁_p := min_le_right _ _
  have hL1 : (1 : ℝ) ≤ logScale N := cc_logScale_one hN2
  have hLpow : ∀ a b : ℕ, a ≤ b → logScale N ^ a ≤ logScale N ^ b := fun a b hab => pow_le_pow_right₀ hL1 hab
  have hLnn : ∀ a : ℕ, 0 ≤ logScale N ^ a := fun a => pow_nonneg (by linarith) a
  have hΛmax_nn : 0 ≤ max Λ_r Λ_p := le_trans hΛ_r.le (le_max_left _ _)
  have hΛ_r' : Λ_r * logScale N ^ m_r ≤ max Λ_r Λ_p * logScale N ^ (max m_r m_p) :=
    mul_le_mul (le_max_left _ _) (hLpow _ _ hm_r) (hLnn _) hΛmax_nn
  have hΛ_p' : Λ_p * logScale N ^ m_p ≤ max Λ_r Λ_p * logScale N ^ (max m_r m_p) :=
    mul_le_mul (le_max_right _ _) (hLpow _ _ hm_p) (hLnn _) hΛmax_nn
  have hTr := cc_SampleTests_mono D hN1nat hk0.le hm_r hK_r hc_r' hΛ_r' (fun x hx => Finset.mem_union_left _ hx)
    (fun x hx => absurd hx (Finset.notMem_empty x)) hTB
  have hTp := cc_SampleTests_mono D hN1nat hk0.le hm_p hK_p hc_p' hΛ_p' (fun x hx => Finset.mem_union_right _ hx)
    (fun x hx => h𝒵_p x hx |> fun _ => hx) hTB
  have hε_p : (N : ℝ) ^ (-c_p) ≤ (N : ℝ) ^ (-c) := cc_rpow_neg_mono hN1nat hcp
  have hpushCore : ∀ n t, H.Prefix D n t → ∃ (Ex : Finset (Fin N)) (Aux : Finset Pos) (lists : ℕ → Finset VisitTest),
      (Ex.card : ℝ) ≤ (N : ℝ) ^ (-c) * D.k ∧ (Aux.card : ℝ) ≤ (N : ℝ) ^ (-c) * D.k ∧ (∀ v ∈ Aux, ‖v‖ ≤ (N : ℝ) ^ (max m_r m_p)) ∧
        ForestLists N D.β D.k (max m_r m_p) (max Ks_r Ks_p) (max Λ_r Λ_p * logScale N ^ (max m_r m_p)) lists ∧
        ∀ i < H.len, i ≤ n → H.time i ≤ t → H.ByPush D i → D.grp (H.rep i) ⊆ Ex ∨
          ∃ l v, Qualifies D.φ D.t₀ (D.γ 0) EStar (max Ks_r Ks_p) (lists l) (D.grp (H.rep i)) v ∧
            (v ∈ Aux ∨ ∃ j ∈ H.before D i, v = (D.γ 0 j).2) := by
    intro n t hP
    exact cc_push_block D H hN1nat hk0.le hm_p hK_p hΛ_p' hε_p (hpushN f N hNp hN2 D hz hD hTp H hH n t hP)
  have hmarksCore : ∀ n t, H.Prefix D n t →
      ((Finset.univ.filter fun j => H.Marked D n t j ∧ j ∉ D.O).card : ℝ) ≤ (N : ℝ) ^ (-c) * D.k := by
    intro n t hP
    exact ((hsN f N hNs hN2 D hz hD H hH n t hP).2).trans
      (mul_le_mul_of_nonneg_right (cc_rpow_neg_mono hN1nat hcs) hk0.le)
  have hencCore : ∀ n t, H.Prefix D n t →
      ((H.enteredBy D (H.ByEncounter D) n).card : ℝ) ≤ (N : ℝ) ^ (-c) * D.k := by
    intro n t hP
    exact (hEN f N hNe hN2 D hz hD H hH n t hP).trans
      (mul_le_mul_of_nonneg_right (cc_rpow_neg_mono hN1nat hce) hk0.le)
  have hreachCore : ∀ n t, H.Prefix D n t → H.Y D t ≤ (N : ℝ) ^ (-c) * D.k * min (sc eH N) (sc eds N) := by
    intro n t hP
    exact (hreachN f N hNr hN2 D hz hD hTr H hH n t hP).2.2.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (cc_rpow_neg_mono hN1nat hcr) hk0.le)
        (le_min (cc_sc_nonneg _ _) (cc_sc_nonneg _ _)))
  exact cc_core D H hD.physical hN2 hH m₀ (max m_r m_p) (max Ks_r Ks_p)
    (max Λ_r Λ_p * logScale N ^ (max m_r m_p)) γ c hγ hγ4 hk0 hk2 hD.ref.size hO hc hεlt hsmall hTB.forest₂
    hpushCore hmarksCore hencCore hreachCore

end ChaosF.Proofs
