module

public import ChaosF.Section3.Proofs.SparseSum3
public import ChaosF.Section2.Proofs.VirialSoftened

/-! # Part F, Section 3: the D-part of the second family and the global sums over the cells (`ss_Dglob`, `ss_glob1`, `ss_glob2`)

Continues `SparseSum3`: the force bound `F r ≤ 2 s²`, the pointwise overlap bound of the D-integrands of all cells of one size
(`sg_Dpt`), its integrated form over a common interval (`sg_Dint`) and the global bound `ss_Dglob`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- `F r ≤ 2 s²` for the softened core force: the force times the distance. -/
lemma sg_Fr (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (N : ℕ) {ε : ℝ} (hε : 0 < ε) (x : Pos) :
    charge N * ‖coreForce ζ ε x‖ * ‖x‖ ≤ 2 * (charge N / ε) := by
  have h := coreForce_le_softened_proof ζ hζ hε x
  have hc := st_charge_nonneg N
  have key : 8 / (ε + ‖x‖) ^ 2 * ‖x‖ ≤ 2 / ε := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hε]
    nlinarith [sq_nonneg (ε - ‖x‖), norm_nonneg x]
  calc charge N * ‖coreForce ζ ε x‖ * ‖x‖ ≤ charge N * (8 / (ε + ‖x‖) ^ 2) * ‖x‖ := by
        gcongr
    _ = charge N * (8 / (ε + ‖x‖) ^ 2 * ‖x‖) := by ring
    _ ≤ charge N * (2 / ε) := mul_le_mul_of_nonneg_left key hc
    _ = 2 * (charge N / ε) := by ring

/-- The D-integrand of the cell of centre `q` and size `V` for the transported marks `(H, a)`. -/
noncomputable def sgDi (ζ : ℝ → ℝ) (ε : ℝ) (A : Finset (Fin N)) (H a V : ℝ) (q : Phase) (γ : ℝ → Config N) (t : ℝ) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧ (i ∈ near A H a t (bigRadius N V) q (γ t) ∨
      j ∈ near A H a t (bigRadius N V) q (γ t))),
    pairF ζ ε (γ t) i j * min (relSize H (γ t i) (γ t j)) V / V ^ 2

/-- The sum over all pairs `i < j` of `F_ij u_ij` (`u` for the scale `H`). -/
noncomputable def sgH (ζ : ℝ → ℝ) (ε : ℝ) (A : Finset (Fin N)) (H : ℝ) (γ : ℝ → Config N) (t : ℝ) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j), pairF ζ ε (γ t) i j * relSize H (γ t i) (γ t j)

lemma sg_budgetD_eq (ζ : ℝ → ℝ) (ε : ℝ) (A : Finset (Fin N)) (H a V : ℝ) (q : Phase) (γ : ℝ → Config N) (t₁ t₂ : ℝ) :
    budgetD ζ ε A H a V q γ t₁ t₂ = ∫ t in t₁..t₂, sgDi ζ ε A H a V q γ t := rfl

lemma sg_pair_nn (ζ : ℝ → ℝ) (ε : ℝ) (γ : ℝ → Config N) (i j : Fin N) (s : ℝ) : 0 ≤ pairF ζ ε (γ s) i j :=
  sci_pair_nn (ζ := ζ) (ε := ε) (γ := γ) i j s

/-- Pointwise overlap bound: the D-integrands of all the cells are at most `2K/V²` times the pair sum `sgH`. -/
lemma sg_Dpt (ζ : ℝ → ℝ) (ε : ℝ) (A : Finset (Fin N)) (S : Finset Phase) (H a V ρ : ℝ) (γ : ℝ → Config N) (t : ℝ)
    (hV : 0 < V) (hH : 0 < H) (K : ℝ)
    (hK : ∀ i ∈ A, ((S.filter (fun q => i ∈ near A H a t ρ q (γ t))).card : ℝ) ≤ K) :
    ∑ q ∈ S, ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧ (i ∈ near A H a t ρ q (γ t) ∨
        j ∈ near A H a t ρ q (γ t))),
      pairF ζ ε (γ t) i j * min (relSize H (γ t i) (γ t j)) V / V ^ 2 ≤
      2 * K / V ^ 2 * sgH ζ ε A H γ t := by
  set g : Fin N → Fin N → ℝ := fun i j => pairF ζ ε (γ t) i j * relSize H (γ t i) (γ t j) / V ^ 2 with hg
  have hgnn : ∀ i j, 0 ≤ g i j := fun i j =>
    div_nonneg (mul_nonneg (sg_pair_nn ζ ε γ i j t) (sm_relSize_nonneg hH _ _)) (sq_nonneg _)
  have h1 : ∑ q ∈ S, ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧ (i ∈ near A H a t ρ q (γ t) ∨
        j ∈ near A H a t ρ q (γ t))),
      pairF ζ ε (γ t) i j * min (relSize H (γ t i) (γ t j)) V / V ^ 2 ≤
      ∑ q ∈ S, ∑ i ∈ A, ∑ j ∈ A, (if i < j ∧ (i ∈ near A H a t ρ q (γ t) ∨
        j ∈ near A H a t ρ q (γ t)) then g i j else 0) := by
    refine Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with hc
    · exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (sg_pair_nn ζ ε γ i j t)) (sq_nonneg V)
    · exact le_refl 0
  have hK' : ∀ i ∈ A, ((S.filter (fun q => i ∈ near A H a t ρ q (γ t))).card : ℝ) ≤ K := hK
  have h2 := ss_or S A (fun q => near A H a t ρ q (γ t)) hK' g hgnn
  have e : ∑ i ∈ A, ∑ j ∈ A, (if i < j then g i j else 0) = sgH ζ ε A H γ t / V ^ 2 := by
    unfold sgH
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div, Finset.sum_filter]
  calc _ ≤ _ := h1
    _ ≤ 2 * K * ∑ i ∈ A, ∑ j ∈ A, (if i < j then g i j else 0) := h2
    _ = 2 * K / V ^ 2 * sgH ζ ε A H γ t := by rw [e]; ring

/-- Continuity of the pair sum `sgH` on a subinterval. -/
lemma sg_H_cont (ζ : ℝ → ℝ) (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) (A : Finset (Fin N)) {lo hi : ℝ}
    {γ : ℝ → Config N} {f : ℝ → Fin N → Pos} (H : ℝ) (hsys : IsSystem ζ ε A lo hi γ f) :
    ContinuousOn (fun t => sgH ζ ε A H γ t) (Icc lo hi) := by
  unfold sgH
  refine continuousOn_finsetSum _ fun i hi' => continuousOn_finsetSum _ fun j hj => ?_
  exact (sci_pairF hζ.smooth.continuousOn hε hsys hi' (Finset.mem_filter.1 hj).1).mul
    (sci_rel hsys H hi' (Finset.mem_filter.1 hj).1)

/-- Integrated form over a common interval: the D-parts of all cells, each over its own subinterval
`[lo, T q]`, are at most `2K/V²` times the integral of the pair sum over `[lo, hi]`. -/
lemma sg_Dint (ζ : ℝ → ℝ) (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) (A : Finset (Fin N)) (S : Finset Phase)
    (γ : ℝ → Config N) (f : ℝ → Fin N → Pos) {lo hi : ℝ} (hsys : IsSystem ζ ε A lo hi γ f) (H a V : ℝ)
    (hV : 0 < V) (hH : 0 < H) (K : ℝ)
    (hK : ∀ t ∈ Icc lo hi, ∀ i ∈ A, ((S.filter (fun q => i ∈ near A H a t (bigRadius N V) q (γ t))).card : ℝ) ≤ K)
    (T : Phase → ℝ) (hT : ∀ q ∈ S, lo ≤ T q ∧ T q ≤ hi) (hlh : lo ≤ hi) :
    ∑ q ∈ S, budgetD ζ ε A H a V q γ lo (T q) ≤ 2 * K / V ^ 2 * ∫ t in lo..hi, sgH ζ ε A H γ t := by
  have hint : ∀ q ∈ S, IntervalIntegrable (sgDi ζ ε A H a V q γ) volume lo hi := fun q _ =>
    (intervalIntegrable_iff_integrableOn_Icc_of_le hlh).mpr
      (sci_D_int hζ.smooth.continuousOn hε hsys H a V (bigRadius N V) q)
  have hnn : ∀ q t, 0 ≤ sgDi ζ ε A H a V q γ t := fun q t =>
    sci_gD_nn (ζ := ζ) (ε := ε) (A := A) (γ := γ) H V hH.le hV.le t a (bigRadius N V) q f
  have hbud : ∀ q ∈ S, budgetD ζ ε A H a V q γ lo (T q) ≤ ∫ t in lo..hi, sgDi ζ ε A H a V q γ t := by
    intro q hq
    rw [sg_budgetD_eq]
    exact intervalIntegral.integral_mono_interval (le_refl lo) (hT q hq).1 (hT q hq).2
      (ae_of_all _ fun t => hnn q t) (hint q hq)
  have hsum_eq : ∑ q ∈ S, ∫ t in lo..hi, sgDi ζ ε A H a V q γ t =
      ∫ t in lo..hi, ∑ q ∈ S, sgDi ζ ε A H a V q γ t :=
    (intervalIntegral.integral_finsetSum fun q hq => hint q hq).symm
  have hIntL : IntervalIntegrable (fun t => ∑ q ∈ S, sgDi ζ ε A H a V q γ t) volume lo hi := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hlh).mpr ?_
    have := integrable_finsetSum (μ := volume.restrict (Icc lo hi)) S
      (f := fun q t => sgDi ζ ε A H a V q γ t)
      (fun q hq => (intervalIntegrable_iff_integrableOn_Icc_of_le hlh).mp (hint q hq))
    exact this
  have hIntR : IntervalIntegrable (fun t => 2 * K / V ^ 2 * sgH ζ ε A H γ t) volume lo hi :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hlh).mpr
      (sg_H_cont ζ hζ hε A H hsys).integrableOn_Icc).const_mul _
  calc ∑ q ∈ S, budgetD ζ ε A H a V q γ lo (T q)
      ≤ ∑ q ∈ S, ∫ t in lo..hi, sgDi ζ ε A H a V q γ t := Finset.sum_le_sum hbud
    _ = ∫ t in lo..hi, ∑ q ∈ S, sgDi ζ ε A H a V q γ t := hsum_eq
    _ ≤ ∫ t in lo..hi, 2 * K / V ^ 2 * sgH ζ ε A H γ t :=
        intervalIntegral.integral_mono_on hlh hIntL hIntR fun t ht => sg_Dpt ζ ε A S H a V (bigRadius N V) γ t hV hH K
          (hK t ht)
    _ = 2 * K / V ^ 2 * ∫ t in lo..hi, sgH ζ ε A H γ t := intervalIntegral.integral_const_mul _ _

/-- **Item 8, `ss_Dglob`**: the D-parts of the cells of one size, each over its own subinterval of `[lo, hi]`, summed over
the centres, are at most `C L^12 / V²` times the integral of `∑ F_ij (|w_ij| + r_ij/H)`. -/
lemma ss_Dglob (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (M₀ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ (P : Params) (A : Finset (Fin N)) (γ : ℝ → Config N)
      (f : ℝ → Fin N → Pos) (lo hi H a V : ℝ) (T : Phase → ℝ), 0 < P.ε → 0 < H → 0 < V →
      IsSystem ζ P.ε A lo hi γ f → lo ≤ hi →
      (∀ q ∈ st_ctr V ((N : ℝ) ^ M₀), lo ≤ T q ∧ T q ≤ hi) →
      ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), budgetD ζ P.ε A H a V q γ lo (T q) ≤
        C * logScale N ^ 12 / V ^ 2 * ∫ t in lo..hi, sgH ζ P.ε A H γ t := by
  obtain ⟨Cs, hCs, hcnt⟩ := ss_cnt
  refine ⟨2 * Cs * 100 ^ 6, by positivity, fun N hN P A γ f lo hi H a V T hε hH hV hsys hlh hT => ?_⟩
  have hK : ∀ t ∈ Icc lo hi, ∀ i ∈ A,
      ((st_ctr V ((N : ℝ) ^ M₀)).filter (fun q => i ∈ near A H a t (bigRadius N V) q (γ t))).card ≤
        Cs * (100 * logScale N ^ 2) ^ 6 := by
    intro t _ i _
    have e : (st_ctr V ((N : ℝ) ^ M₀)).filter (fun q => i ∈ near A H a t (bigRadius N V) q (γ t)) =
        (st_ctr V ((N : ℝ) ^ M₀)).filter (fun q => ‖mark H a t (γ t i) - q‖ ≤ bigRadius N V) :=
      Finset.filter_congr fun q _ => by
        simp only [near, Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨‹i ∈ A›, h⟩⟩
    rw [e]
    exact hcnt N hN M₀ V _ hV
  have := sg_Dint ζ hζ hε A (st_ctr V ((N : ℝ) ^ M₀)) γ f hsys H a V hV hH _ hK T hT hlh
  calc _ ≤ _ := this
    _ = _ := by ring

/-- The label sum of the B-integrand (`budgetB` without the prefactor), summed over all labels. -/
noncomputable def sgBeta (ζ : ℝ → ℝ) (ε : ℝ) (A : Finset (Fin N)) (γ : ℝ → Config N) (f : ℝ → Fin N → Pos) (t : ℝ) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ A.erase i, mu (‖(γ t i).1 - (γ t j).1‖ / ε) *
    (‖f t i‖ + ∑ l ∈ A.erase i, pairF ζ ε (γ t) i l)

/-- The mixed term of the B-integrand, summed over all labels. -/
noncomputable def sgTri (ζ : ℝ → ℝ) (ε : ℝ) (A : Finset (Fin N)) (γ : ℝ → Config N) (t : ℝ) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ A.erase i, ∑ l ∈ A.erase i, pairF ζ ε (γ t) i l * mu (‖(γ t i).1 - (γ t j).1‖ / ε)

lemma sg_mu_cont {ζ : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) {A : Finset (Fin N)} {lo hi : ℝ} {γ : ℝ → Config N}
    {f : ℝ → Fin N → Pos} (hsys : IsSystem ζ ε A lo hi γ f) {i j : Fin N} (hi' : i ∈ A) (hj : j ∈ A) :
    ContinuousOn (fun t => mu (‖(γ t i).1 - (γ t j).1‖ / ε)) (Icc lo hi) := by
  unfold mu
  refine ContinuousOn.inv₀ (continuousOn_const.add
    (((sci_pos hsys hi').1.sub (sci_pos hsys hj).1).norm.div_const ε)) ?_
  intro t ht
  have : 0 ≤ ‖(γ t i).1 - (γ t j).1‖ / ε := div_nonneg (norm_nonneg _) hε.le
  linarith

lemma sg_beta_cont (ζ : ℝ → ℝ) (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) (A : Finset (Fin N)) {lo hi : ℝ}
    {γ : ℝ → Config N} {f : ℝ → Fin N → Pos} (hsys : IsSystem ζ ε A lo hi γ f) :
    ContinuousOn (fun t => sgBeta ζ ε A γ f t) (Icc lo hi) := by
  unfold sgBeta
  refine continuousOn_finsetSum _ fun i hi' => continuousOn_finsetSum _ fun j hj => ?_
  have hj' : j ∈ A := Finset.mem_of_mem_erase hj
  refine (sg_mu_cont hε hsys hi' hj').mul ?_
  exact ((hsys.exterior i hi').norm).add (continuousOn_finsetSum _ fun l hl =>
    sci_pairF hζ.smooth.continuousOn hε hsys hi' (Finset.mem_of_mem_erase hl))

lemma sg_tri_cont (ζ : ℝ → ℝ) (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) (A : Finset (Fin N)) {lo hi : ℝ}
    {γ : ℝ → Config N} {f : ℝ → Fin N → Pos} (hsys : IsSystem ζ ε A lo hi γ f) :
    ContinuousOn (fun t => sgTri ζ ε A γ t) (Icc lo hi) := by
  unfold sgTri
  refine continuousOn_finsetSum _ fun i hi' => continuousOn_finsetSum _ fun j hj =>
    continuousOn_finsetSum _ fun l hl => ?_
  exact (sci_pairF hζ.smooth.continuousOn hε hsys hi' (Finset.mem_of_mem_erase hl)).mul
    (sg_mu_cont hε hsys hi' (Finset.mem_of_mem_erase hj))

/-- Pointwise: the B-integrand is at most `k ∑|f| + mixed term`. -/
lemma sg_beta_le (ζ : ℝ → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (A : Finset (Fin N)) (γ : ℝ → Config N) (f : ℝ → Fin N → Pos)
    (t : ℝ) (k : ℝ) (hk : (A.card : ℝ) ≤ k) :
    sgBeta ζ ε A γ f t ≤ k * ∑ i ∈ A, ‖f t i‖ + sgTri ζ ε A γ t := by
  have hmu1 : ∀ i j, mu (‖(γ t i).1 - (γ t j).1‖ / ε) ≤ 1 := fun i j => by
    unfold mu
    have : 0 ≤ ‖(γ t i).1 - (γ t j).1‖ / ε := div_nonneg (norm_nonneg _) hε
    exact inv_le_one_of_one_le₀ (by linarith)
  have hmu0 : ∀ i j, 0 ≤ mu (‖(γ t i).1 - (γ t j).1‖ / ε) := fun i j => by
    unfold mu
    have : 0 ≤ ‖(γ t i).1 - (γ t j).1‖ / ε := div_nonneg (norm_nonneg _) hε
    exact inv_nonneg.2 (by linarith)
  have e : ∀ i j, mu (‖(γ t i).1 - (γ t j).1‖ / ε) * (‖f t i‖ + ∑ l ∈ A.erase i, pairF ζ ε (γ t) i l) =
      mu (‖(γ t i).1 - (γ t j).1‖ / ε) * ‖f t i‖ +
        ∑ l ∈ A.erase i, pairF ζ ε (γ t) i l * mu (‖(γ t i).1 - (γ t j).1‖ / ε) := by
    intro i j
    rw [mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have h1 : ∑ i ∈ A, ∑ j ∈ A.erase i, mu (‖(γ t i).1 - (γ t j).1‖ / ε) * ‖f t i‖ ≤
      k * ∑ i ∈ A, ‖f t i‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    calc ∑ j ∈ A.erase i, mu (‖(γ t i).1 - (γ t j).1‖ / ε) * ‖f t i‖
        ≤ ∑ j ∈ A.erase i, ‖f t i‖ :=
          Finset.sum_le_sum fun j _ => mul_le_of_le_one_left (norm_nonneg _) (hmu1 i j)
      _ = ((A.erase i).card : ℝ) * ‖f t i‖ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k * ‖f t i‖ := mul_le_mul_of_nonneg_right
          ((Nat.cast_le.2 Finset.card_erase_le).trans hk) (norm_nonneg _)
  unfold sgBeta sgTri
  simp only [e, Finset.sum_add_distrib]
  linarith

/-- Pointwise overlap bound for the B-parts of all cells: the cell sums of the B-integrands are at most `K` times `sgBeta`. -/
lemma sg_Bpt (ζ : ℝ → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (A : Finset (Fin N)) (S : Finset Phase) (H a ρ : ℝ)
    (γ : ℝ → Config N) (f : ℝ → Fin N → Pos) (t : ℝ) (K : ℝ)
    (hK : ∀ i, ((S.filter (fun q => ‖mark H a t (γ t i) - q‖ ≤ ρ)).card : ℝ) ≤ K) :
    ∑ q ∈ S, ∑ i ∈ near A H a t ρ q (γ t), ∑ j ∈ (near A H a t ρ q (γ t)).erase i,
      mu (‖(γ t i).1 - (γ t j).1‖ / ε) * (‖f t i‖ + ∑ l ∈ A.erase i, pairF ζ ε (γ t) i l) ≤
      K * sgBeta ζ ε A γ f t := by
  have hx0 : ∀ i j, 0 ≤ mu (‖(γ t i).1 - (γ t j).1‖ / ε) * (‖f t i‖ + ∑ l ∈ A.erase i, pairF ζ ε (γ t) i l) :=
    fun i j => by
      have h1 : 0 ≤ mu (‖(γ t i).1 - (γ t j).1‖ / ε) := by
        unfold mu
        have : 0 ≤ ‖(γ t i).1 - (γ t j).1‖ / ε := div_nonneg (norm_nonneg _) hε
        exact inv_nonneg.2 (by linarith)
      exact mul_nonneg h1 (add_nonneg (norm_nonneg _)
        (Finset.sum_nonneg fun l _ => sg_pair_nn ζ ε γ i l t))
  have hg0 : ∀ i, 0 ≤ ∑ j ∈ A.erase i, mu (‖(γ t i).1 - (γ t j).1‖ / ε) *
      (‖f t i‖ + ∑ l ∈ A.erase i, pairF ζ ε (γ t) i l) := fun i => Finset.sum_nonneg fun j _ => hx0 i j
  have h1 : ∑ q ∈ S, ∑ i ∈ near A H a t ρ q (γ t), ∑ j ∈ (near A H a t ρ q (γ t)).erase i,
      mu (‖(γ t i).1 - (γ t j).1‖ / ε) * (‖f t i‖ + ∑ l ∈ A.erase i, pairF ζ ε (γ t) i l) ≤
      ∑ q ∈ S, ∑ i ∈ near A H a t ρ q (γ t), ∑ j ∈ A.erase i, mu (‖(γ t i).1 - (γ t j).1‖ / ε) *
        (‖f t i‖ + ∑ l ∈ A.erase i, pairF ζ ε (γ t) i l) := by
    refine Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun i _ => ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase i (Finset.filter_subset _ _))
      (fun j _ _ => hx0 i j)
  have h2 := sb_wsum S A (fun i => mark H a t (γ t i)) ρ hK _ hg0
  exact h1.trans (h2.trans (le_of_eq rfl))

/-- The B-part of the cells over a common interval: the sum of the budgets `budgetB` is at most `s²/V³` times `K`
times the integral of `sgBeta`. -/
lemma sg_Bint (ζ : ℝ → ℝ) (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) (A : Finset (Fin N)) (S : Finset Phase)
    (γ : ℝ → Config N) (f : ℝ → Fin N → Pos) {lo hi : ℝ} (hsys : IsSystem ζ ε A lo hi γ f) (H a V : ℝ)
    (hV : 0 < V) (K : ℝ)
    (hK : ∀ t ∈ Icc lo hi, ∀ i, ((S.filter (fun q => ‖mark H a t (γ t i) - q‖ ≤ bigRadius N V)).card : ℝ) ≤ K)
    (T : Phase → ℝ) (hT : ∀ q ∈ S, lo ≤ T q ∧ T q ≤ hi) (hlh : lo ≤ hi) :
    ∑ q ∈ S, budgetB ζ ε A H a V q γ f lo (T q) ≤
      charge N / ε / V ^ 3 * (K * ∫ t in lo..hi, sgBeta ζ ε A γ f t) := by
  have hc0 : 0 ≤ charge N / ε / V ^ 3 :=
    div_nonneg (div_nonneg (st_charge_nonneg N) hε.le) (pow_nonneg hV.le 3)
  have hbB : ∀ q, IntervalIntegrable (fun t => ∑ i ∈ near A H a t (bigRadius N V) q (γ t),
      ∑ j ∈ (near A H a t (bigRadius N V) q (γ t)).erase i,
        mu (‖(γ t i).1 - (γ t j).1‖ / ε) * (‖f t i‖ + ∑ l ∈ A.erase i, pairF ζ ε (γ t) i l)) volume lo hi :=
    fun q => (intervalIntegrable_iff_integrableOn_Icc_of_le hlh).mpr
      (sci_B_int hζ.smooth.continuousOn hε hsys H a V (bigRadius N V) q)
  have hnn : ∀ q t, 0 ≤ ∑ i ∈ near A H a t (bigRadius N V) q (γ t),
      ∑ j ∈ (near A H a t (bigRadius N V) q (γ t)).erase i,
        mu (‖(γ t i).1 - (γ t j).1‖ / ε) * (‖f t i‖ + ∑ l ∈ A.erase i, pairF ζ ε (γ t) i l) :=
    fun q t => sci_gB_nn (ζ := ζ) (ε := ε) (A := A) (γ := γ) (f := f) H a (bigRadius N V) q hε t
  have hbud : ∀ q ∈ S, budgetB ζ ε A H a V q γ f lo (T q) ≤ charge N / ε / V ^ 3 *
      ∫ t in lo..hi, ∑ i ∈ near A H a t (bigRadius N V) q (γ t),
        ∑ j ∈ (near A H a t (bigRadius N V) q (γ t)).erase i,
          mu (‖(γ t i).1 - (γ t j).1‖ / ε) * (‖f t i‖ + ∑ l ∈ A.erase i, pairF ζ ε (γ t) i l) := by
    intro q hq
    unfold budgetB
    exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval (le_refl lo) (hT q hq).1 (hT q hq).2
      (ae_of_all _ fun t => hnn q t) (hbB q)) hc0
  have hsum_eq : ∑ q ∈ S, charge N / ε / V ^ 3 * ∫ t in lo..hi, ∑ i ∈ near A H a t (bigRadius N V) q (γ t),
      ∑ j ∈ (near A H a t (bigRadius N V) q (γ t)).erase i,
        mu (‖(γ t i).1 - (γ t j).1‖ / ε) * (‖f t i‖ + ∑ l ∈ A.erase i, pairF ζ ε (γ t) i l) =
      charge N / ε / V ^ 3 * ∫ t in lo..hi, ∑ q ∈ S, ∑ i ∈ near A H a t (bigRadius N V) q (γ t),
      ∑ j ∈ (near A H a t (bigRadius N V) q (γ t)).erase i,
        mu (‖(γ t i).1 - (γ t j).1‖ / ε) * (‖f t i‖ + ∑ l ∈ A.erase i, pairF ζ ε (γ t) i l) := by
    rw [← Finset.mul_sum, intervalIntegral.integral_finsetSum fun q _ => hbB q]
  have hIntL : IntervalIntegrable (fun t => ∑ q ∈ S, ∑ i ∈ near A H a t (bigRadius N V) q (γ t),
      ∑ j ∈ (near A H a t (bigRadius N V) q (γ t)).erase i,
        mu (‖(γ t i).1 - (γ t j).1‖ / ε) * (‖f t i‖ + ∑ l ∈ A.erase i, pairF ζ ε (γ t) i l)) volume lo hi := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hlh).mpr ?_
    exact integrable_finsetSum (μ := volume.restrict (Icc lo hi)) S
      (f := fun q t => ∑ i ∈ near A H a t (bigRadius N V) q (γ t),
        ∑ j ∈ (near A H a t (bigRadius N V) q (γ t)).erase i,
          mu (‖(γ t i).1 - (γ t j).1‖ / ε) * (‖f t i‖ + ∑ l ∈ A.erase i, pairF ζ ε (γ t) i l))
      (fun q _ => (intervalIntegrable_iff_integrableOn_Icc_of_le hlh).mp (hbB q))
  have hIntR : IntervalIntegrable (fun t => K * sgBeta ζ ε A γ f t) volume lo hi :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hlh).mpr
      (sg_beta_cont ζ hζ hε A hsys).integrableOn_Icc).const_mul K
  calc ∑ q ∈ S, budgetB ζ ε A H a V q γ f lo (T q)
      ≤ ∑ q ∈ S, charge N / ε / V ^ 3 * ∫ t in lo..hi, ∑ i ∈ near A H a t (bigRadius N V) q (γ t),
        ∑ j ∈ (near A H a t (bigRadius N V) q (γ t)).erase i,
          mu (‖(γ t i).1 - (γ t j).1‖ / ε) * (‖f t i‖ + ∑ l ∈ A.erase i, pairF ζ ε (γ t) i l) :=
        Finset.sum_le_sum hbud
    _ = charge N / ε / V ^ 3 * ∫ t in lo..hi, ∑ q ∈ S, ∑ i ∈ near A H a t (bigRadius N V) q (γ t),
        ∑ j ∈ (near A H a t (bigRadius N V) q (γ t)).erase i,
          mu (‖(γ t i).1 - (γ t j).1‖ / ε) * (‖f t i‖ + ∑ l ∈ A.erase i, pairF ζ ε (γ t) i l) := hsum_eq
    _ ≤ charge N / ε / V ^ 3 * ∫ t in lo..hi, K * sgBeta ζ ε A γ f t :=
        mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hlh hIntL hIntR fun t ht =>
          sg_Bpt ζ hε.le A S H a (bigRadius N V) γ f t K (hK t ht)) hc0
    _ = charge N / ε / V ^ 3 * (K * ∫ t in lo..hi, sgBeta ζ ε A γ f t) := by
        rw [intervalIntegral.integral_const_mul]

/-- The total of the label sums of the B-integrand over `[0, tf]`. -/
lemma sg_beta_total (ζ : ℝ → ℝ) (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) (A : Finset (Fin N)) (γ : ℝ → Config N)
    (f : ℝ → Fin N → Pos) {tf : ℝ} (h0 : 0 ≤ tf) (hsys : IsSystem ζ ε A 0 tf γ f) (k : ℝ) (hk : (A.card : ℝ) ≤ k) :
    ∫ t in (0 : ℝ)..tf, sgBeta ζ ε A γ f t ≤
      k * (∫ t in (0 : ℝ)..tf, ∑ i ∈ A, ‖f t i‖) + ∫ t in (0 : ℝ)..tf, sgTri ζ ε A γ t := by
  have hI1 : IntervalIntegrable (fun t => k * ∑ i ∈ A, ‖f t i‖) volume 0 tf :=
    (st_int_f h0 hsys).const_mul k
  have hI2 : IntervalIntegrable (fun t => sgTri ζ ε A γ t) volume 0 tf :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h0).mpr (sg_tri_cont ζ hζ hε A hsys).integrableOn_Icc
  have hIB : IntervalIntegrable (fun t => sgBeta ζ ε A γ f t) volume 0 tf :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h0).mpr (sg_beta_cont ζ hζ hε A hsys).integrableOn_Icc
  have e : k * (∫ t in (0 : ℝ)..tf, ∑ i ∈ A, ‖f t i‖) + ∫ t in (0 : ℝ)..tf, sgTri ζ ε A γ t =
      ∫ t in (0 : ℝ)..tf, (k * ∑ i ∈ A, ‖f t i‖ + sgTri ζ ε A γ t) := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_add hI1 hI2]
  rw [e]
  exact intervalIntegral.integral_mono_on h0 hIB (hI1.add hI2) fun t _ =>
    sg_beta_le ζ hε.le A γ f t k hk

/-- The velocity-weighted pair sum is continuous on the interval. -/
lemma sg_W_cont (ζ : ℝ → ℝ) (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) (A : Finset (Fin N)) {lo hi : ℝ}
    {γ : ℝ → Config N} {f : ℝ → Fin N → Pos} (hsys : IsSystem ζ ε A lo hi γ f) :
    ContinuousOn (fun t => ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j),
      pairF ζ ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖) (Icc lo hi) := by
  refine continuousOn_finsetSum _ fun i hi' => continuousOn_finsetSum _ fun j hj => ?_
  exact (sci_pairF hζ.smooth.continuousOn hε hsys hi' (Finset.mem_filter.1 hj).1).mul
    ((sci_pos hsys hi').2.sub (sci_pos hsys (Finset.mem_filter.1 hj).1).2).norm

/-- The pair sum `sgH` over `[0, tf]` (or any interval inside `[0, 2H]`): the velocity part is given by the work bound
`B`, the position part is at most `k² S2/H` per unit time, where `S2` bounds `F_ij r_ij` for all pairs. -/
lemma sg_Hint (ζ : ℝ → ℝ) (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) (A : Finset (Fin N)) (γ : ℝ → Config N)
    (f : ℝ → Fin N → Pos) {tf : ℝ} (h0 : 0 ≤ tf) (hsys : IsSystem ζ ε A 0 tf γ f) (H : ℝ) (hH : 0 < H)
    (T0 : ℝ) (htf : tf ≤ T0) (k : ℝ) (hk : (A.card : ℝ) ≤ k) (hk0 : 0 ≤ k) (S2 B : ℝ) (hS2 : 0 ≤ S2)
    (hFr : ∀ t ∈ Icc (0 : ℝ) tf, ∀ i ∈ A, ∀ j ∈ A, pairF ζ ε (γ t) i j * ‖(γ t i).1 - (γ t j).1‖ ≤ S2)
    (hwork : ∫ t in (0 : ℝ)..tf, ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j),
      pairF ζ ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖ ≤ B) :
    ∫ t in (0 : ℝ)..tf, sgH ζ ε A H γ t ≤ B + T0 * (k ^ 2 * S2 / H) := by
  have hpt : ∀ t ∈ Icc (0 : ℝ) tf, sgH ζ ε A H γ t ≤
      (∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j), pairF ζ ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖) +
        k ^ 2 * S2 / H := by
    intro t ht
    have e : sgH ζ ε A H γ t = (∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j),
        pairF ζ ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖) +
        ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j), pairF ζ ε (γ t) i j * ‖(γ t i).1 - (γ t j).1‖ / H := by
      unfold sgH relSize
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [e]
    refine add_le_add le_rfl ?_
    have hterm : ∀ i ∈ A, ∀ j ∈ A.filter (fun j => i < j),
        pairF ζ ε (γ t) i j * ‖(γ t i).1 - (γ t j).1‖ / H ≤ S2 / H := fun i hi j hj =>
      div_le_div_of_nonneg_right (hFr t ht i hi j (Finset.mem_filter.1 hj).1) hH.le
    calc ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j), pairF ζ ε (γ t) i j * ‖(γ t i).1 - (γ t j).1‖ / H
        ≤ ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j), S2 / H :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hterm i hi j hj
      _ = ∑ i ∈ A, ((A.filter (fun j => i < j)).card : ℝ) * (S2 / H) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ A, (A.card : ℝ) * (S2 / H) := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (div_nonneg hS2 hH.le)
          exact_mod_cast (Finset.card_filter_le _ _)
      _ = (A.card : ℝ) * (A.card * (S2 / H)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k ^ 2 * S2 / H := by
          have hA0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
          have : (A.card : ℝ) * (A.card * (S2 / H)) ≤ k * (k * (S2 / H)) :=
            mul_le_mul hk (mul_le_mul hk le_rfl (div_nonneg hS2 hH.le) hk0) (mul_nonneg hA0 (div_nonneg hS2 hH.le))
              hk0
          calc _ ≤ k * (k * (S2 / H)) := this
            _ = k ^ 2 * S2 / H := by ring
  have hWI : IntervalIntegrable (fun t => ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j),
      pairF ζ ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖) volume 0 tf :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h0).mpr (sg_W_cont ζ hζ hε A hsys).integrableOn_Icc
  have hHI : IntervalIntegrable (fun t => sgH ζ ε A H γ t) volume 0 tf :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h0).mpr (sg_H_cont ζ hζ hε A H hsys).integrableOn_Icc
  have hCI : IntervalIntegrable (fun _ : ℝ => k ^ 2 * S2 / H) volume 0 tf := intervalIntegrable_const
  calc ∫ t in (0 : ℝ)..tf, sgH ζ ε A H γ t
      ≤ ∫ t in (0 : ℝ)..tf, ((∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j),
          pairF ζ ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖) + k ^ 2 * S2 / H) :=
        intervalIntegral.integral_mono_on h0 hHI (hWI.add hCI) fun t ht => hpt t ht
    _ = (∫ t in (0 : ℝ)..tf, ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j),
          pairF ζ ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖) + k ^ 2 * S2 / H * tf := by
        rw [intervalIntegral.integral_add hWI hCI, intervalIntegral.integral_const]
        simp [mul_comm]
    _ ≤ B + T0 * (k ^ 2 * S2 / H) := by
        have h1 : k ^ 2 * S2 / H * tf ≤ k ^ 2 * S2 / H * T0 := by
          have hk2 : 0 ≤ k ^ 2 * S2 / H := div_nonneg (mul_nonneg (sq_nonneg k) hS2) hH.le
          exact mul_le_mul_of_nonneg_left htf hk2
        linarith [mul_comm (k ^ 2 * S2 / H) T0, h1, hwork]

end ChaosF.Proofs
