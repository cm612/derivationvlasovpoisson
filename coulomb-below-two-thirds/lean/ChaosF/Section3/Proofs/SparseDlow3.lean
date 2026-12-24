module

public import ChaosF.Section3.Proofs.SparseDlow2

/-! # Part F, Section 3: integrals of the cell terms (`sd_low`, third part)

The integral of one cell term over `[0, t_f]` is `4/V²` times the integrals of `sdW`, `sdX` over `[0, T₁]`
(`sd_cell_int`); the number of labels in a cell is integrable (`sd_cnt_int`), and the centres of one mesh
overlap boundedly (`sd_cnt_sum_const`); the `r/H`-part of a pair is bounded pointwise (`sd_pairF_r`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- `∫_0^{t_f}` of one cell term is `4/V²` times the integrals of `sdW` and `sdX` over `[0, T₁]`. -/
lemma sd_cell_int (ζ : ℝ → ℝ) (hζ : ContinuousOn ζ (Ici 0)) (P : Params) (A : Finset (Fin N))
    (entry : Fin N → ℝ) (γ : ℝ → Config N) (f : ℝ → Fin N → Pos) (tf V : ℝ) (q : Phase)
    (hε : 0 < P.ε) (hH : 0 < P.H) (h0 : 0 ≤ tf) (hsys : IsSystem ζ P.ε A 0 tf γ f) :
    ∫ t in (0 : ℝ)..tf, sdCellTerm ζ P A entry γ tf V q t =
      4 / V ^ 2 * ((∫ t in (0 : ℝ)..st_T1 P A entry γ tf V q, sdW ζ P A entry γ V q t) +
        ∫ t in (0 : ℝ)..st_T1 P A entry γ tf V q, sdX ζ P A entry γ V q t) := by
  have hT0 := st_T1_nonneg P A entry γ tf V q h0
  have hTf := st_T1_le P A entry γ tf V q h0
  have hWi : IntervalIntegrable (fun t => sdW ζ P A entry γ V q t) volume 0 tf :=
    sd_W_int hζ hε hsys P.H V q h0
  have hXi : IntervalIntegrable (fun t => sdX ζ P A entry γ V q t) volume 0 tf :=
    sd_X_int hζ hε hsys P.H V q h0 hH
  have hg : IntervalIntegrable
      (fun t => 4 / V ^ 2 * (sdW ζ P A entry γ V q t + sdX ζ P A entry γ V q t)) volume 0 tf :=
    (hWi.add hXi).const_mul _
  have hsub : ∀ {g : ℝ → ℝ}, IntervalIntegrable g volume 0 tf →
      IntervalIntegrable g volume 0 (st_T1 P A entry γ tf V q) := fun hg' =>
    hg'.mono_set (by rw [Set.uIcc_of_le hT0, Set.uIcc_of_le h0]; exact Set.Icc_subset_Icc le_rfl hTf)
  calc ∫ t in (0 : ℝ)..tf, sdCellTerm ζ P A entry γ tf V q t
      = ∫ t in (0 : ℝ)..st_T1 P A entry γ tf V q,
          4 / V ^ 2 * (sdW ζ P A entry γ V q t + sdX ζ P A entry γ V q t) :=
        sd_ite_int h0 hT0 hTf hg
    _ = _ := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add (hsub hWi) (hsub hXi)]

/-- The number of labels of a cell at time `t` is interval integrable. -/
lemma sd_cnt_int {ζ : ℝ → ℝ} {ε : ℝ} {A : Finset (Fin N)} {tf : ℝ} {γ : ℝ → Config N}
    {f : ℝ → Fin N → Pos} (hsys : IsSystem ζ ε A 0 tf γ f) (H V : ℝ) (q : Phase) (h0 : 0 ≤ tf) :
    IntervalIntegrable (fun t => ((near A H 0 t (10 * V) q (γ t)).card : ℝ)) volume 0 tf := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le h0]
  have hI : IntegrableOn (fun t => ∑ i ∈ A, if i ∈ near A H 0 t (10 * V) q (γ t) then (1 : ℝ) else 0)
      (Icc 0 tf) :=
    sci_ite_sum A (fun _ _ => (1 : ℝ)) (fun t i => i ∈ near A H 0 t (10 * V) q (γ t))
      (fun _ _ => continuousOn_const) (fun i hi => sci_meas hsys hi H 0 (10 * V) q)
  refine hI.congr_fun (fun t _ => ?_) measurableSet_Icc
  dsimp only
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (show near A H 0 t (10 * V) q (γ t) ⊆ A from Finset.filter_subset _ _),
    Finset.sum_const,
    nsmul_eq_mul, mul_one]

/-- The centres of one mesh overlap boundedly: `∑_q #near(10V) ≤ K · #A` with `K` independent of all data. -/
lemma sd_cnt_sum_const : ∃ K : ℝ, 0 < K ∧ ∀ (P : Params) (A : Finset (Fin N)) (γ : ℝ → Config N)
    (t V M : ℝ), 0 < V →
      ∑ q ∈ st_ctr V M, ((near A P.H 0 t (10 * V) q (γ t)).card : ℝ) ≤ K * A.card := by
  obtain ⟨C, hC, hb⟩ := sb_count
  refine ⟨C * 10 ^ 6, by positivity, fun P A γ t V M hV => ?_⟩
  have hK : ∀ i : Fin N, (((st_ctr V M).filter (fun c => ‖mark P.H 0 t (γ t i) - c‖ ≤ 10 * V)).card : ℝ)
      ≤ C * 10 ^ 6 := by
    intro i
    exact hb V 10 (st_ctr V M) hV (by norm_num) (fun c hc => ((st_mem hV c).1 hc).1)
      (mark P.H 0 t (γ t i))
  exact sb_sum (st_ctr V M) A (fun i => mark P.H 0 t (γ t i)) (10 * V) hK

/-- Monotonicity of the neighbourhood sets in the radius. -/
lemma sd_near_mono (A : Finset (Fin N)) (H a t : ℝ) {ρ ρ' : ℝ} (h : ρ ≤ ρ') (c : Phase) (Z : Config N) :
    (near A H a t ρ c Z).card ≤ (near A H a t ρ' c Z).card := by
  apply Finset.card_le_card
  intro i hi
  unfold near at hi ⊢
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, hi.2.trans h⟩

/-- The `r/H`-part of one pair is bounded pointwise: `F_ij r_ij / H ≤ 2 charge / (ε H)`. -/
lemma sd_pairF_r (ζ : ℝ → ℝ) (hζ : Cutoff ζ) {ε H : ℝ} (hε : 0 < ε) (hH : 0 < H) (Z : Config N)
    (i j : Fin N) :
    pairF ζ ε Z i j * (‖(Z i).1 - (Z j).1‖ / H) ≤ charge N / ε * 2 / H := by
  unfold pairF
  have hr0 : 0 ≤ ‖(Z i).1 - (Z j).1‖ := norm_nonneg _
  have hF := coreForce_le_softened_proof ζ hζ hε ((Z i).1 - (Z j).1)
  have hc : 0 ≤ charge N := st_charge_nonneg N
  have key : 8 * (‖(Z i).1 - (Z j).1‖ / (ε + ‖(Z i).1 - (Z j).1‖) ^ 2) ≤ 2 / ε := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hε]
    nlinarith [sq_nonneg (ε - ‖(Z i).1 - (Z j).1‖), hr0]
  have h1 : charge N * ‖coreForce ζ ε ((Z i).1 - (Z j).1)‖ * (‖(Z i).1 - (Z j).1‖ / H) ≤
      charge N * (8 / (ε + ‖(Z i).1 - (Z j).1‖) ^ 2) * (‖(Z i).1 - (Z j).1‖ / H) := by
    gcongr
  have h2 : charge N * (8 / (ε + ‖(Z i).1 - (Z j).1‖) ^ 2) * (‖(Z i).1 - (Z j).1‖ / H) =
      charge N / H * (8 * (‖(Z i).1 - (Z j).1‖ / (ε + ‖(Z i).1 - (Z j).1‖) ^ 2)) := by
    field_simp
  have h3 : charge N / H * (8 * (‖(Z i).1 - (Z j).1‖ / (ε + ‖(Z i).1 - (Z j).1‖) ^ 2)) ≤
      charge N / H * (2 / ε) := by
    apply mul_le_mul_of_nonneg_left key (by positivity)
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ _ := h3
    _ = charge N / ε * 2 / H := by ring

/-- The `r/H`-part of a cell at time `t`: the pair sum over `S` is at most `#S² · 2 charge/(εH)`. -/
lemma sd_pairsum_r (ζ : ℝ → ℝ) (hζ : Cutoff ζ) {ε H : ℝ} (hε : 0 < ε) (hH : 0 < H) (Z : Config N)
    (S : Finset (Fin N)) :
    ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), pairF ζ ε Z i j * (‖(Z i).1 - (Z j).1‖ / H) ≤
      (S.card : ℝ) * ((S.card : ℝ) * (charge N / ε * 2 / H)) := by
  have hnn : ∀ i j : Fin N, 0 ≤ pairF ζ ε Z i j * (‖(Z i).1 - (Z j).1‖ / H) := fun i j =>
    mul_nonneg (mul_nonneg (st_charge_nonneg N) (norm_nonneg _)) (div_nonneg (norm_nonneg _) hH.le)
  calc ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), pairF ζ ε Z i j * (‖(Z i).1 - (Z j).1‖ / H)
      ≤ ∑ i ∈ S, ∑ j ∈ S, charge N / ε * 2 / H := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun j _ _ => hnn i j) (Finset.sum_le_sum fun j _ => ?_)
        exact sd_pairF_r ζ hζ hε hH Z i j
    _ = (S.card : ℝ) * ((S.card : ℝ) * (charge N / ε * 2 / H)) := by
        simp [Finset.sum_const, nsmul_eq_mul]

end ChaosF.Proofs
