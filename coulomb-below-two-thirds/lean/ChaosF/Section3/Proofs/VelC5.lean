module

public import ChaosF.Section3.Proofs.VelC4
public import ChaosF.Section3.Proofs.MkDataB
public import ChaosF.Section3.Proofs.EncCount
public import ChaosF.Section3.Proofs.EncGeom
public import ChaosF.Section3.Proofs.RegBootClass

/-! # Part F, Section 3: velocity centres, the claim (FILE VelC5, prefix `vlc_` and `vc5_`)

`vlc_claim`: a family of separated velocity centres, launched far from the launch velocities of the labels
before the prefix, has at most `N^(-c₂) k` elements. It combines `vlc_family_le` (the balance), the bound
`Work.signed_score_bumps` (`vlc_BumpsStmt`, third conjunct with `U' = R`) and `mk_data` (the data of the
work estimates on a prefix). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

/-- A power `N^y` with `y > 0` eventually exceeds any constant. -/
lemma vc5_eventually (y : ℝ) (hy : 0 < y) (K : ℝ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → K ≤ (N : ℝ) ^ y := by
  have h := (tendsto_rpow_atTop hy).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (h.eventually_ge_atTop K)
  exact ⟨N₀, fun N hN => hN₀ N hN⟩

/-- The pure real inequality: the gain divided by `R²` is at most `2 k y`. -/
lemma vc5_gain {k W R s y : ℝ} (hk : 1 ≤ k) (hW : 0 < W) (hWR : W ≤ R) (hs : 0 ≤ s) (hy0 : 0 ≤ y)
    (hy1 : y ≤ 1) (hsm : k * (s ^ 2 / W ^ 2) ≤ y ^ 2) :
    (k ^ (3 / 2 : ℝ) * W * s + k ^ 2 * s ^ 2) / R ^ 2 ≤ 2 * k * y := by
  have hk0 : 0 < k := by linarith
  have hR : 0 < R := lt_of_lt_of_le hW hWR
  have hr2 : (k ^ (1 / 2 : ℝ)) ^ 2 = k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk0.le]; norm_num
  have hr0 : 0 ≤ k ^ (1 / 2 : ℝ) := Real.rpow_nonneg hk0.le _
  have hk32 : k ^ (3 / 2 : ℝ) = k * k ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hk0, Real.rpow_one]
  set r := k ^ (1 / 2 : ℝ) with hr
  set u := r * s / W with hu
  have hu0 : 0 ≤ u := by positivity
  have hu2 : u ^ 2 = k * (s ^ 2 / W ^ 2) := by
    rw [hu, div_pow, mul_pow, hr2]; ring
  have huy : u ≤ y := by nlinarith
  have hW2 : W ^ 2 ≤ R ^ 2 := by nlinarith
  have hWW : 0 < W ^ 2 := pow_pos hW 2
  have h1 : (k * r * W * s) / R ^ 2 ≤ k * y := by
    have hW2' : W / R ^ 2 ≤ 1 / W := by
      rw [div_le_div_iff₀ (pow_pos hR 2) hW]; nlinarith
    have e : k * r * W * s / R ^ 2 = k * (r * s) * (W / R ^ 2) := by ring
    rw [e]
    calc k * (r * s) * (W / R ^ 2) ≤ k * (r * s) * (1 / W) :=
          mul_le_mul_of_nonneg_left hW2' (by positivity)
      _ = k * u := by rw [hu]; ring
      _ ≤ k * y := mul_le_mul_of_nonneg_left huy hk0.le
  have h2 : k ^ 2 * s ^ 2 / R ^ 2 ≤ k * y := by
    have h3 : k ^ 2 * s ^ 2 / R ^ 2 ≤ k ^ 2 * s ^ 2 / W ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) hWW hW2
    have h4 : k ^ 2 * s ^ 2 / W ^ 2 = k * (k * (s ^ 2 / W ^ 2)) := by ring
    have h5 : k * (k * (s ^ 2 / W ^ 2)) ≤ k * y ^ 2 := mul_le_mul_of_nonneg_left hsm hk0.le
    have h6 : k * y ^ 2 ≤ k * y := mul_le_mul_of_nonneg_left (by nlinarith) hk0.le
    linarith
  rw [hk32, add_div]
  linarith [h1, h2]

/-- Members of a set `I` containing the labels of `A` entered by time `t`, at times `u ≤ t`. -/
lemma vc5_members_eq {N : ℕ} (A : Finset (Fin N)) (e : Fin N → ℝ) {t u : ℝ} (hut : u ≤ t) :
    Sparse.members (A.filter fun j => e j ≤ t) e u = Sparse.members A e u := by
  unfold Sparse.members
  ext j
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨hA, -⟩, hj⟩; exact ⟨hA, hj⟩
  · rintro ⟨hA, hj⟩; exact ⟨⟨hA, hj.trans hut⟩, hj⟩

/-- The internal work does not change when the member sets agree on `[0, t]`. -/
lemma vc5_ZB_eq {N : ℕ} (ζ : ℝ → ℝ) (P : Work.Pars) (I A : Finset (Fin N)) (e : Fin N → ℝ)
    (γ : ℝ → Config N) {t : ℝ} (ht : 0 ≤ t) (hI : ∀ u ∈ Icc 0 t, Sparse.members I e u = Sparse.members A e u)
    (a : ℝ → Phase → Pos) :
    Work.ZB ζ P I e γ t a = Work.ZB ζ P A e γ t a := by
  unfold Work.ZB Work.pairs
  apply intervalIntegral.integral_congr
  intro u hu
  rw [Set.uIcc_of_le ht] at hu
  simp only [hI u hu]

/-- The exterior integral does not change when the member sets agree on `[0, t]`. -/
lemma vc5_ext_eq {N : ℕ} (ζ : ℝ → ℝ) (ε : ℝ) (I A : Finset (Fin N)) (e : Fin N → ℝ)
    (γ : ℝ → Config N) {t : ℝ} (ht : 0 ≤ t) (hI : ∀ u ∈ Icc 0 t, Sparse.members I e u = Sparse.members A e u) :
    (∫ u in (0 : ℝ)..t, ∑ j ∈ Sparse.members I e u, ‖Work.acc ζ ε (Sparse.members I e u) (γ u) j‖) =
    ∫ u in (0 : ℝ)..t, ∑ j ∈ Sparse.members A e u, ‖Work.acc ζ ε (Sparse.members A e u) (γ u) j‖ := by
  apply intervalIntegral.integral_congr
  intro u hu
  rw [Set.uIcc_of_le ht] at hu
  simp only [hI u hu]

/-- A label before its entry has velocity within `sc eWr N / 100` of its launch velocity. -/
lemma vc5_launch {T pad : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ} {D : Block N} {H : Entries N} (hD : D.Physical T pad f)
    (hpad : D.tf < pad) {Cf cf C c : ℝ} {m : ℕ} (hC : ChaosData T pad Cf cf f)
    (hRB : H.RegularBounds D f C c m) (hN : 2 ≤ N)
    (hN0 : 16 * sc eds N + 8 * |Cf| * sc eH N ≤ sc eWr N / 100) (j : Fin N)
    (hj : H.entry D j ∈ Icc 0 D.tf) :
    ‖(D.γ (H.entry D j) j).2 - (D.γ 0 j).2‖ ≤ sc eWr N / 100 := by
  have h := ec_free D H hD hpad hC hRB hN hN0 j hj le_rfl
  have h2 := norm_snd_le (Sparse.mark (sc eH N) 0 (H.entry D j) (D.γ (H.entry D j) j) -
    Sparse.mark (sc eH N) 0 0 (D.γ 0 j))
  have e : (Sparse.mark (sc eH N) 0 (H.entry D j) (D.γ (H.entry D j) j) -
      Sparse.mark (sc eH N) 0 0 (D.γ 0 j)).2 = (D.γ (H.entry D j) j).2 - (D.γ 0 j).2 := by
    simp [Sparse.mark]
  rw [e] at h2
  exact h2.trans h

/-- The velocity equation of the label `i` of the full system, in the form of `vlc_family_le`. -/
lemma vc5_hv {T pad : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ} {D : Block N} (hD : D.Physical T pad f) {t : ℝ} (htf : t ≤ D.tf)
    {ζ : ℝ → ℝ} (hζ : D.ζ = ζ) (i : Fin N) (u : ℝ) (hu : u ∈ Icc 0 t) :
    HasDerivWithinAt (fun s => (D.γ s i).2) (vlcA ζ D.ε D.γ i u) (Icc 0 t) u := by
  subst hζ
  have hsys := mk_sys_univ D hD htf
  have h := hsys.velocity i (Finset.mem_univ _) u hu
  simpa [vlcA] using h

/-- The force on the velocity of `i` from `j` is continuous on `[0, t]` (the charge is removed). -/
lemma vc5_hcont {T pad : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ} {D : Block N} (hD : D.Physical T pad f) (hN : 2 ≤ N) {t : ℝ}
    (htf : t ≤ D.tf) {ζ : ℝ → ℝ} (hζ : D.ζ = ζ) (i j : Fin N) :
    ContinuousOn (fun u => coreForce ζ D.ε ((D.γ u i).1 - (D.γ u j).1)) (Icc 0 t) := by
  subst hζ
  have hq : charge N ≠ 0 := by unfold charge; positivity
  have h := ((rbc_term_cont hD hN i j).mono (Icc_subset_Icc_right htf)).const_smul (charge N)⁻¹
  refine h.congr ?_
  intro u _
  simp [smul_smul, hq]

/-- **The claim**: a family of separated velocity centres, launched far from the launch velocities of the labels
before the prefix, has at most `N^(-c₂) k` elements. -/
theorem vlc_claim (hB : vlc_BumpsStmt) (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ)
    (K CR c₁ : ℝ) (hK : RegK T pad Cf cf K) (hCR : 1 ≤ CR) (hc₁ : 0 < c₁) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N,
      D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f → ∀ H : Entries N, H.IsHistory D →
      ∀ n t, H.Prefix D n t → ∀ R : ℝ, (N : ℝ) ^ c₁ * sc eW N ≤ R → R ≤ (N : ℝ) ^ (-c₁) →
      ∀ (n' : ℕ) (c : Fin n' → Phase) (τ : Fin n' → ℝ) (i : Fin n' → Fin N), (n' : ℝ) ≤ D.k →
        (∀ α, τ α ∈ Icc 0 t) → (∀ α, i α ∈ H.before D n ∧ H.entry D (i α) ≤ τ α) →
        (∀ α, (c α).2 = (D.γ (τ α) (i α)).2) →
        (∀ α, ∀ l ∈ H.before D n, H.entry D l ≤ τ α → 100 * R < ‖(c α).2 - (D.γ 0 l).2‖) →
        (∀ α β, α ≠ β → 100 * R ≤ ‖(c α).2 - (c β).2‖) → (n' : ℝ) ≤ (N : ℝ) ^ (-c₂) * D.k := by
  obtain ⟨C₀, hC₀, N₁, hDat⟩ := mk_data ζ hζ T pad Cf cf m₀ m₁ K CR hK hCR
  obtain ⟨C, hCpos, N₂, hBh⟩ := hB ζ hζ T pad Cf cf (1 / 100000) C₀ (1 / 400000)
    (by unfold sigmaStar eta; norm_num) hC₀ (by unfold sigmaStar eta; norm_num) 3 vlc_psi
    vlc_psi_contDiff (fun x hx => vlc_psi_one hx) (fun x hx => vlc_psi_zero hx) vlc_psi_range
  obtain ⟨L, hL0, hLb⟩ := vlc_grad_bound
  obtain ⟨Cr, cr, hCr', hcr, mr, N₁r, hRK⟩ := hK m₀ m₁ CR (by linarith)
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min (1 / 400000 : ℝ) c₁ := ⟨_, rfl⟩
  have hmpos : 0 < m := by rw [hm]; exact lt_min (by norm_num) hc₁
  have hmle1 : m ≤ 1 / 400000 := by rw [hm]; exact min_le_left _ _
  have hmle2 : m ≤ c₁ := by rw [hm]; exact min_le_right _ _
  obtain ⟨N₃, hN₃⟩ := vc5_eventually (m / 2) (by linarith) (2 * C + L * C₀)
  obtain ⟨N₄, hN₄⟩ := vc5_eventually (-eH) (by unfold eH eta; norm_num) 2
  obtain ⟨N₅, hN₅⟩ := ec_free_N0 Cf
  obtain ⟨N₆, hN₆⟩ := ec_pad_large pad
  refine ⟨m / 2, by linarith, N₁ + N₂ + N₁r + N₃ + N₄ + N₅ + N₆ + 2, ?_⟩
  intro f N hN hN2 D hζD hR' H hH n t hP R hR1 hR2 n' c τ i hk hτ hi hc hfar hsep
  have hN1' : N₁ ≤ N := by omega
  have hN2' : N₂ ≤ N := by omega
  have hN1r' : N₁r ≤ N := by omega
  have hN3' : N₃ ≤ N := by omega
  have hN4' : N₄ ≤ N := by omega
  have hN5' : N₅ ≤ N := by omega
  have hN6' : N₆ ≤ N := by omega
  have hNx : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < N := by linarith
  have hPhys := hR'.physical
  have hCd := hR'.data
  have hpad : D.tf < pad := lt_of_le_of_lt hPhys.range.2 (hN₆ N hN6' hCd.pad_pos)
  have hN0 := hN₅ N hN5'
  have hRB := hRK f hCd N hN1r' hN2 D hPhys hR'.m₀_eq hR'.k_low hR'.k_up hR'.ref hR'.force H hH
  have hBd := hDat f N hN1' hN2 D hζD hR' H hH n t hP
  obtain ⟨hcur, -, -⟩ := hP
  have ht0 : 0 ≤ t := hcur.2.1
  have htf : t ≤ D.tf := hcur.2.2.1
  have hεpos : 0 < D.ε := block_eps_pos D hN2
  have hWpos : 0 < sc eW N := Real.rpow_pos_of_pos hNpos _
  have hWne : sc eW N ≠ 0 := hWpos.ne'
  have hεne : D.ε ≠ 0 := hεpos.ne'
  have hWle1 : sc eW N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hNx (by unfold eW eta; norm_num)
  have hHle : 2 * sc eH N ≤ 1 := by
    have h := hN₄ N hN4'
    have e : sc eH N = ((N : ℝ) ^ (-eH))⁻¹ := by
      unfold sc; rw [← Real.rpow_neg hNpos.le, neg_neg]
    have hp : 0 < (N : ℝ) ^ (-eH) := Real.rpow_pos_of_pos hNpos _
    rw [e, ← div_eq_mul_inv, div_le_one hp]
    linarith
  have hTh : (2 * sc eH N * sc eW N / D.ε) * (D.ε / sc eW N) ≤ 1 := by
    have e : (2 * sc eH N * sc eW N / D.ε) * (D.ε / sc eW N) = 2 * sc eH N := by
      field_simp
    rw [e]; exact hHle
  obtain ⟨-, hZ⟩ := hBh N hN2' hN2 ⟨sc eW N, D.ε, D.k, 2 * sc eH N * sc eW N / D.ε, 0⟩ (H.before D n)
    (H.entry D) D.γ t hBd hWle1 hTh
  -- the radius
  have hc1 : (1 : ℝ) ≤ (N : ℝ) ^ c₁ := Real.one_le_rpow hNx hc₁.le
  have hsc_le_R : sc eW N ≤ R := le_trans (le_mul_of_one_le_left hWpos.le hc1) hR1
  have hRpos : 0 < R := lt_of_lt_of_le hWpos hsc_le_R
  have hR_le1 : R ≤ 1 := hR2.trans (Real.rpow_le_one_of_one_le_of_nonpos hNx (by linarith))
  have hWR_eWr : sc eWr N ≤ R := by
    have h1 : sc eWr N ≤ sc eW N := by
      unfold sc; exact Real.rpow_le_rpow_of_exponent_le hNx (by unfold eWr eW eta; norm_num)
    linarith
  -- the family
  obtain ⟨I', hI'⟩ : ∃ I' : Finset (Fin N), I' = (H.before D n).filter (fun j => H.entry D j ≤ t) :=
    ⟨_, rfl⟩
  have hI'mem : ∀ j ∈ I', j ∈ H.before D n ∧ H.entry D j ≤ t := by
    intro j hj; rw [hI', Finset.mem_filter] at hj; exact hj
  have hIeq : ∀ u ∈ Icc 0 t, Sparse.members I' (H.entry D) u = Sparse.members (H.before D n) (H.entry D) u := by
    intro u hu; rw [hI']; exact vc5_members_eq _ _ hu.2
  have he : ∀ j ∈ I', 0 ≤ H.entry D j ∧ H.entry D j ≤ t := fun j hj =>
    ⟨entry_nonneg D hPhys.range.1 H (fun k hk => hH.range k hk) j, (hI'mem j hj).2⟩
  have hi' : ∀ α, i α ∈ I' ∧ H.entry D (i α) ≤ τ α := fun α => by
    refine ⟨?_, (hi α).2⟩
    rw [hI', Finset.mem_filter]
    exact ⟨(hi α).1, (hi α).2.trans (hτ α).2⟩
  have h0 : ∀ j ∈ I', ∀ α, H.entry D j ≤ τ α →
      vlc_psi (R⁻¹ • ((D.γ (H.entry D j) j).2 - (c α).2)) = 0 := by
    intro j hj α hle
    obtain ⟨hjb, hjt⟩ := hI'mem j hj
    have hmem : H.entry D j ∈ Icc 0 D.tf := ⟨(he j hj).1, hjt.trans htf⟩
    have hl := vc5_launch hPhys hpad hCd hRB hN2 hN0 j hmem
    have hfa := hfar α j hjb hle
    have tri : (c α).2 - (D.γ 0 j).2 =
        ((c α).2 - (D.γ (H.entry D j) j).2) + ((D.γ (H.entry D j) j).2 - (D.γ 0 j).2) := by abel
    have hn : ‖(c α).2 - (D.γ 0 j).2‖ ≤ ‖(c α).2 - (D.γ (H.entry D j) j).2‖ +
        ‖(D.γ (H.entry D j) j).2 - (D.γ 0 j).2‖ := by
      have := norm_add_le ((c α).2 - (D.γ (H.entry D j) j).2) ((D.γ (H.entry D j) j).2 - (D.γ 0 j).2)
      rwa [← tri] at this
    have hq : 10 * R ≤ ‖(c α).2 - (D.γ (H.entry D j) j).2‖ := by linarith
    apply vlc_far_zero hRpos
    rw [norm_sub_rev]; exact hq
  have hfam := vlc_family_le (N := N) ⟨sc eW N, D.ε, D.k, 2 * sc eH N * sc eW N / D.ε, 0⟩ ζ D.γ ht0 hRpos
    hL0 hLb I' (H.entry D) he (fun j _ u hu => vc5_hv hPhys htf hζD j u hu)
    (fun i j => vc5_hcont hPhys hN2 htf hζD i j) c τ i hτ hi' hc h0 hsep
  rw [vc5_ZB_eq ζ _ I' (H.before D n) (H.entry D) D.γ ht0 hIeq] at hfam
  rw [vc5_ext_eq ζ _ I' (H.before D n) (H.entry D) D.γ ht0 hIeq] at hfam
  have hextB := hBd.exteriorB
  have hk0 : 0 ≤ D.k := by linarith [hBd.pos.2.2.1]
  -- the gain
  have hs0 : 0 ≤ Real.sqrt (charge N / D.ε) := Real.sqrt_nonneg _
  have hs2 : (Real.sqrt (charge N / D.ε)) ^ 2 = charge N / D.ε :=
    Real.sq_sqrt (div_nonneg (sv_charge_nonneg N) hεpos.le)
  have hy2 : ((N : ℝ) ^ (-(1 / 200000 : ℝ))) ^ 2 = (N : ℝ) ^ (-(1 / 100000 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
  have hy1 : (N : ℝ) ^ (-(1 / 200000 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hNx (by norm_num)
  have hy0 : 0 ≤ (N : ℝ) ^ (-(1 / 200000 : ℝ)) := Real.rpow_nonneg hNpos.le _
  have hsm : D.k * (Real.sqrt (charge N / D.ε) ^ 2 / sc eW N ^ 2) ≤ ((N : ℝ) ^ (-(1 / 200000 : ℝ))) ^ 2 := by
    rw [hs2, hy2]; exact hBd.small
  have hgain : Work.gain ⟨sc eW N, D.ε, D.k, 2 * sc eH N * sc eW N / D.ε, 0⟩ N / R ^ 2 ≤
      2 * D.k * (N : ℝ) ^ (-(1 / 200000 : ℝ)) := by
    unfold Work.gain Work.s
    exact vc5_gain hBd.pos.2.2.1 hWpos hsc_le_R hs0 hy0 hy1 hsm
  have hab : (N : ℝ) ^ (1 / 400000 : ℝ) * (N : ℝ) ^ (-(1 / 200000 : ℝ)) = (N : ℝ) ^ (-(1 / 400000 : ℝ)) := by
    rw [← Real.rpow_add hNpos]; norm_num
  have hbd2 : C * (N : ℝ) ^ (1 / 400000 : ℝ) * Work.gain ⟨sc eW N, D.ε, D.k, 2 * sc eH N * sc eW N / D.ε, 0⟩ N / R ^ 2
      ≤ 2 * C * D.k * (N : ℝ) ^ (-(1 / 400000 : ℝ)) := by
    rw [mul_div_assoc]
    calc _ ≤ C * (N : ℝ) ^ (1 / 400000 : ℝ) * (2 * D.k * (N : ℝ) ^ (-(1 / 200000 : ℝ))) :=
          mul_le_mul_of_nonneg_left hgain (mul_nonneg hCpos.le (Real.rpow_nonneg hNpos.le _))
      _ = 2 * C * D.k * (N : ℝ) ^ (-(1 / 400000 : ℝ)) := by
          rw [show C * (N : ℝ) ^ (1 / 400000 : ℝ) * (2 * D.k * (N : ℝ) ^ (-(1 / 200000 : ℝ))) =
            2 * C * D.k * ((N : ℝ) ^ (1 / 400000 : ℝ) * (N : ℝ) ^ (-(1 / 200000 : ℝ))) by ring, hab]
  -- the bound on the internal work
  have hbd := (hZ n' c τ hk hτ).2 R hsc_le_R hR_le1 hsep
  have hA := le_trans hbd hbd2
  -- the exterior work
  have hB2 := mul_le_mul_of_nonneg_left hextB (show 0 ≤ R⁻¹ * L from mul_nonneg (inv_nonneg.2 hRpos.le) hL0)
  have hcc : (N : ℝ) ^ (-c₁) * (N : ℝ) ^ c₁ = 1 := by rw [← Real.rpow_add hNpos]; simp
  have hRW : sc eW N / R ≤ (N : ℝ) ^ (-c₁) := by
    rw [div_le_iff₀ hRpos]
    calc sc eW N = (N : ℝ) ^ (-c₁) * ((N : ℝ) ^ c₁ * sc eW N) := by rw [← mul_assoc, hcc, one_mul]
      _ ≤ (N : ℝ) ^ (-c₁) * R := mul_le_mul_of_nonneg_left hR1 (Real.rpow_nonneg hNpos.le _)
  have hB3 : R⁻¹ * L * (C₀ * D.k * sc eW N) ≤ L * C₀ * D.k * (N : ℝ) ^ (-c₁) := by
    have e : R⁻¹ * L * (C₀ * D.k * sc eW N) = L * C₀ * D.k * (sc eW N / R) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hRW (mul_nonneg (mul_nonneg hL0 hC₀.le) hk0)
  have hfinal : (n' : ℝ) ≤ 2 * C * D.k * (N : ℝ) ^ (-(1 / 400000 : ℝ)) + L * C₀ * D.k * (N : ℝ) ^ (-c₁) := by
    linarith [hfam, hA, hB2, hB3]
  -- comparison of the exponents with `p = N^(-m/2)`
  set p : ℝ := (N : ℝ) ^ (-(m / 2)) with hp
  have hp0 : 0 ≤ p := Real.rpow_nonneg hNpos.le _
  have hpp : (N : ℝ) ^ (-m) = p * p := by
    rw [hp, ← Real.rpow_add hNpos]; congr 1; ring
  have hq : (N : ℝ) ^ (-(1 / 400000 : ℝ)) ≤ (N : ℝ) ^ (-m) :=
    Real.rpow_le_rpow_of_exponent_le hNx (by linarith)
  have hr : (N : ℝ) ^ (-c₁) ≤ (N : ℝ) ^ (-m) :=
    Real.rpow_le_rpow_of_exponent_le hNx (by linarith)
  have hKp : (2 * C + L * C₀) * p ≤ 1 := by
    have h1 := hN₃ N hN3'
    have h2 : (N : ℝ) ^ (m / 2) * p = 1 := by
      rw [hp, ← Real.rpow_add hNpos]; simp
    calc (2 * C + L * C₀) * p ≤ (N : ℝ) ^ (m / 2) * p := mul_le_mul_of_nonneg_right h1 hp0
      _ = 1 := h2
  have h1 : 2 * C * D.k * (N : ℝ) ^ (-(1 / 400000 : ℝ)) ≤ 2 * C * D.k * (p * p) := by
    rw [← hpp]; exact mul_le_mul_of_nonneg_left hq (mul_nonneg (mul_nonneg (by norm_num) hCpos.le) hk0)
  have h2 : L * C₀ * D.k * (N : ℝ) ^ (-c₁) ≤ L * C₀ * D.k * (p * p) := by
    rw [← hpp]; exact mul_le_mul_of_nonneg_left hr (mul_nonneg (mul_nonneg hL0 hC₀.le) hk0)
  have key : (2 * C + L * C₀) * p * (D.k * p) ≤ 1 * (D.k * p) :=
    mul_le_mul_of_nonneg_right hKp (mul_nonneg hk0 hp0)
  have e2 : (2 * C + L * C₀) * p * (D.k * p) = 2 * C * D.k * (p * p) + L * C₀ * D.k * (p * p) := by ring
  linarith [hfinal, h1, h2, key, e2]

end ChaosF.Proofs
