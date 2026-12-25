module

public import ChaosF.Section3.Proofs.LnSB
public import ChaosF.Section3.Proofs.LnM

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse Real MeasureTheory Set Filter Topology

variable {ι : Type*} [DecidableEq ι]

/-- `G' = Σ_{i≠j} χ_iχ_j⟪DT w,w⟫ + 2 Σ_{i≠j} χ_j⟪B_j(z_i),α_i⟫`. -/
noncomputable def la_GpS (H V a : ℝ) (c : Phase) (t ε : ℝ) (z : ι → Phase) (α : ι → Pos)
    (A : Finset ι) : ℝ :=
  (∑ i ∈ A, ∑ j ∈ A, if i ≠ j then la_cw H V a c t (z i) * la_cw H V a c t (z j)
      * inner ℝ (la_DT ε ((z i).1 - (z j).1) ((z i).2 - (z j).2)) ((z i).2 - (z j).2) else 0)
  + 2 * ∑ i ∈ A, ∑ j ∈ A, if i ≠ j then la_cw H V a c t (z j)
      * inner ℝ (la_Bj H V a c t ε (z i) (z j)) (α i) else 0

/-- `K = Σ_{i≠j} χ_iχ_j |w_ij|²/(ε+r_ij)`. -/
noncomputable def la_KS (H V a : ℝ) (c : Phase) (t ε : ℝ) (z : ι → Phase) (A : Finset ι) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ A, if i ≠ j then la_cw H V a c t (z i) * la_cw H V a c t (z j)
      * (‖(z i).2 - (z j).2‖ ^ 2 / (ε + ‖(z i).1 - (z j).1‖)) else 0

/-- `Pd = Σ_{i≠j} χ_iχ_j F_ij`. -/
noncomputable def la_PdS (ζ : ℝ → ℝ) (q ε H V a : ℝ) (c : Phase) (t : ℝ) (z : ι → Phase)
    (A : Finset ι) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ A, if i ≠ j then la_cw H V a c t (z i) * la_cw H V a c t (z j)
      * la_F ζ q ε ((z i).1 - (z j).1) else 0

/-- `Pr = Σ_{(i,l,j) distinct} χ_jχ_i p_j(i,l)`, `p_j(i,l) = p(x_i, x_l; x_j)`. -/
noncomputable def la_PrS (ζ : ℝ → ℝ) (q ε H V a : ℝ) (c : Phase) (t : ℝ) (z : ι → Phase)
    (A : Finset ι) : ℝ :=
  ∑ i ∈ A, ∑ l ∈ A, ∑ j ∈ A, if i ≠ j ∧ i ≠ l ∧ j ≠ l then
    la_cw H V a c t (z j) * la_cw H V a c t (z i) * la_p ζ q ε (z i).1 (z l).1 (z j).1 else 0

/-- `m₁ = Σ_{i∈A} η_i`. -/
noncomputable def la_m1S (H V a : ℝ) (c : Phase) (t : ℝ) (z : ι → Phase) (A : Finset ι) : ℝ :=
  ∑ i ∈ A, la_ew H V a c t (z i)

/-- `𝒟 = Σ_{i≠l} m_il (η_i + η_l) F_il`, `m_il = min(u_il, V)/V`. -/
noncomputable def la_DS (ζ : ℝ → ℝ) (q ε H V a : ℝ) (c : Phase) (t : ℝ) (z : ι → Phase)
    (A : Finset ι) : ℝ :=
  ∑ i ∈ A, ∑ l ∈ A, if i ≠ l then (min (relSize H (z i) (z l)) V / V)
      * (la_ew H V a c t (z i) + la_ew H V a c t (z l)) * la_F ζ q ε ((z i).1 - (z l).1) else 0

/-- `Σ_i η_i ‖f_i‖`. -/
noncomputable def la_FS (H V a : ℝ) (c : Phase) (t : ℝ) (z : ι → Phase) (f : ι → Pos)
    (A : Finset ι) : ℝ :=
  ∑ i ∈ A, la_ew H V a c t (z i) * ‖f i‖

/-- The tail `T = Σ_{i ∈ A \ W} Σ_{j ∈ A, j ≠ i} χ_iχ_j |w_ij|²/(ε+r_ij)`. -/
noncomputable def la_TS (H V a : ℝ) (c : Phase) (t ε : ℝ) (z : ι → Phase) (W A : Finset ι) : ℝ :=
  ∑ i ∈ A, if i ∉ W then ∑ j ∈ A, if i ≠ j then la_cw H V a c t (z i) * la_cw H V a c t (z j)
      * (‖(z i).2 - (z j).2‖ ^ 2 / (ε + ‖(z i).1 - (z j).1‖)) else 0 else 0

/-- Index condition of the triple sums: `(i,l,j)` pairwise distinct. -/
lemma I3_swap (i l j : ι) :
    (l ≠ j ∧ l ≠ i ∧ j ≠ i) ↔ (i ≠ j ∧ i ≠ l ∧ j ≠ l) :=
  ⟨fun h => ⟨h.2.2.symm, h.2.1.symm, h.1.symm⟩, fun h => ⟨h.2.2.symm, h.2.1.symm, h.1.symm⟩⟩

/-- Pointwise splitting of the `l`-sum in `α_i`, for one pair `(i,j)`. -/
lemma gp_step (A : Finset ι) (c : ι → ℝ) (F : ι → ι → ℝ) (B n : ι → ι → Pos) (f α : ι → Pos)
    (hα : ∀ i ∈ A, α i = ∑ l ∈ A, (if l ≠ i then F i l • n i l else 0) + f i)
    (i j : ι) (hi : i ∈ A) (hj : j ∈ A) :
    (if i ≠ j then c j * inner ℝ (B i j) (α i) else 0)
      = (if i ≠ j then c j * inner ℝ (B i j) (f i) else 0)
        + (if i ≠ j then c j * F i j * inner ℝ (B i j) (n i j) else 0)
        + ∑ l ∈ A, (if i ≠ j ∧ i ≠ l ∧ j ≠ l then c j * F i l * inner ℝ (B i j) (n i l) else 0) := by
  by_cases hij : i ≠ j
  · have pw : ∀ l, inner ℝ (B i j) (if l ≠ i then F i l • n i l else 0)
        = (if l = j then F i l * inner ℝ (B i j) (n i l) else 0)
          + (if i ≠ j ∧ i ≠ l ∧ j ≠ l then F i l * inner ℝ (B i j) (n i l) else 0) := by
      intro l
      by_cases hli : l = i
      · subst hli; simp [hij]
      · by_cases hlj : l = j
        · subst hlj; simp [hli, hij, real_inner_smul_right]
        · simp [hli, hlj, hij, real_inner_smul_right, Ne.symm hli, Ne.symm hlj]
    have hsum : inner ℝ (B i j) (∑ l ∈ A, (if l ≠ i then F i l • n i l else 0))
        = F i j * inner ℝ (B i j) (n i j) + ∑ l ∈ A,
          (if i ≠ j ∧ i ≠ l ∧ j ≠ l then F i l * inner ℝ (B i j) (n i l) else 0) := by
      rw [inner_sum]
      simp only [pw, Finset.sum_add_distrib]
      congr 1
      simp [hj]
    rw [if_pos hij, if_pos hij, if_pos hij, hα i hi, inner_add_right, hsum]
    simp only [mul_add, Finset.mul_sum, mul_ite, mul_zero, mul_assoc]
    ring
  · simp [hij]

/-- Identity c1 (split of `Σ_{i≠j} χ_j⟪B_j(z_i),α_i⟫`). -/
lemma gp_split (A : Finset ι) (c : ι → ℝ) (F : ι → ι → ℝ) (B n : ι → ι → Pos) (f α : ι → Pos)
    (hα : ∀ i ∈ A, α i = ∑ l ∈ A, (if l ≠ i then F i l • n i l else 0) + f i) :
    ∑ i ∈ A, ∑ j ∈ A, (if i ≠ j then c j * inner ℝ (B i j) (α i) else 0)
      = ∑ i ∈ A, ∑ j ∈ A, (if i ≠ j then c j * inner ℝ (B i j) (f i) else 0)
        + ∑ i ∈ A, ∑ j ∈ A, (if i ≠ j then c j * F i j * inner ℝ (B i j) (n i j) else 0)
        + ∑ i ∈ A, ∑ l ∈ A, ∑ j ∈ A,
          (if i ≠ j ∧ i ≠ l ∧ j ≠ l then c j * F i l * inner ℝ (B i j) (n i l) else 0) := by
  have e : ∀ i ∈ A, ∀ j ∈ A, (if i ≠ j then c j * inner ℝ (B i j) (α i) else 0)
      = (if i ≠ j then c j * inner ℝ (B i j) (f i) else 0)
        + (if i ≠ j then c j * F i j * inner ℝ (B i j) (n i j) else 0)
        + ∑ l ∈ A, (if i ≠ j ∧ i ≠ l ∧ j ≠ l then c j * F i l * inner ℝ (B i j) (n i l) else 0) :=
    fun i hi j hj => gp_step A c F B n f α hα i j hi hj
  rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => e i hi j hj))]
  simp only [Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl rfl)
    (Finset.sum_congr rfl (fun i _ => Finset.sum_comm))

/-- Identity c2: the pair part is antisymmetric, `2 Q₁ = Σ (B_j(z_i) - B_j(z_l))`. -/
lemma gp_sym (A : Finset ι) (c : ι → ℝ) (F : ι → ι → ℝ) (B n : ι → ι → Pos)
    (hF : ∀ i l, F l i = F i l) (hn : ∀ i l, n l i = -n i l) :
    2 * ∑ i ∈ A, ∑ l ∈ A, ∑ j ∈ A,
        (if i ≠ j ∧ i ≠ l ∧ j ≠ l then c j * F i l * inner ℝ (B i j) (n i l) else 0)
      = ∑ i ∈ A, ∑ l ∈ A, ∑ j ∈ A,
        (if i ≠ j ∧ i ≠ l ∧ j ≠ l then c j * F i l * inner ℝ (B i j - B l j) (n i l) else 0) := by
  let G : ι → ι → ι → ℝ := fun i l j =>
    (if i ≠ j ∧ i ≠ l ∧ j ≠ l then c j * F i l * inner ℝ (B i j) (n i l) else 0)
  let H : ι → ι → ι → ℝ := fun i l j =>
    (if i ≠ j ∧ i ≠ l ∧ j ≠ l then c j * F i l * inner ℝ (B l j) (n i l) else 0)
  have c1 : ∑ i ∈ A, ∑ l ∈ A, ∑ j ∈ A, G i l j = ∑ i ∈ A, ∑ l ∈ A, ∑ j ∈ A, G l i j :=
    Finset.sum_comm
  have c2 : ∀ i l j, G l i j = -H i l j := by
    intro i l j
    by_cases h : i ≠ j ∧ i ≠ l ∧ j ≠ l
    · have h' := (I3_swap i l j).mpr h
      show (if l ≠ j ∧ l ≠ i ∧ j ≠ i then c j * F l i * inner ℝ (B l j) (n l i) else 0)
        = -(if i ≠ j ∧ i ≠ l ∧ j ≠ l then c j * F i l * inner ℝ (B l j) (n i l) else 0)
      rw [if_pos h', if_pos h, hF, hn, inner_neg_right]
      ring
    · have h' : ¬ (l ≠ j ∧ l ≠ i ∧ j ≠ i) := fun hh => h ((I3_swap i l j).mp hh)
      show (if l ≠ j ∧ l ≠ i ∧ j ≠ i then c j * F l i * inner ℝ (B l j) (n l i) else 0)
        = -(if i ≠ j ∧ i ≠ l ∧ j ≠ l then c j * F i l * inner ℝ (B l j) (n i l) else 0)
      rw [if_neg h', if_neg h, neg_zero]
  have c3 : ∑ i ∈ A, ∑ l ∈ A, ∑ j ∈ A, G l i j
      = -∑ i ∈ A, ∑ l ∈ A, ∑ j ∈ A, H i l j := by
    simp only [c2, Finset.sum_neg_distrib]
  have c4 : ∑ i ∈ A, ∑ l ∈ A, ∑ j ∈ A,
        (if i ≠ j ∧ i ≠ l ∧ j ≠ l then c j * F i l * inner ℝ (B i j - B l j) (n i l) else 0)
      = ∑ i ∈ A, ∑ l ∈ A, ∑ j ∈ A, (G i l j - H i l j) := by
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun l _ =>
      Finset.sum_congr rfl (fun j _ => ?_)))
    show _ = (if i ≠ j ∧ i ≠ l ∧ j ≠ l then c j * F i l * inner ℝ (B i j) (n i l) else 0)
      - (if i ≠ j ∧ i ≠ l ∧ j ≠ l then c j * F i l * inner ℝ (B l j) (n i l) else 0)
    split_ifs <;> simp [inner_sub_left, mul_sub]
  rw [c4]
  simp only [Finset.sum_sub_distrib]
  rw [c1, c3]
  ring

/-- Identity c3: `G'` in terms of the force, pair and triple parts. -/
lemma la_GpS_split (ζ : ℝ → ℝ) (q ε H V a : ℝ) (c : Phase) (t : ℝ) (z : ι → Phase)
    (α f : ι → Pos) (A : Finset ι)
    (hα : ∀ i ∈ A, α i = ∑ l ∈ A, (if l ≠ i then la_F ζ q ε ((z i).1 - (z l).1)
        • (‖(z i).1 - (z l).1‖⁻¹ • ((z i).1 - (z l).1)) else 0) + f i) :
    la_GpS H V a c t ε z α A
      = (∑ i ∈ A, ∑ j ∈ A, if i ≠ j then la_cw H V a c t (z i) * la_cw H V a c t (z j)
          * inner ℝ (la_DT ε ((z i).1 - (z j).1) ((z i).2 - (z j).2)) ((z i).2 - (z j).2) else 0)
        + 2 * ∑ i ∈ A, ∑ j ∈ A, (if i ≠ j then la_cw H V a c t (z j)
          * inner ℝ (la_Bj H V a c t ε (z i) (z j)) (f i) else 0)
        + 2 * ∑ i ∈ A, ∑ j ∈ A, (if i ≠ j then la_cw H V a c t (z j)
          * la_F ζ q ε ((z i).1 - (z j).1)
          * inner ℝ (la_Bj H V a c t ε (z i) (z j)) (‖(z i).1 - (z j).1‖⁻¹ • ((z i).1 - (z j).1))
          else 0)
        + ∑ i ∈ A, ∑ l ∈ A, ∑ j ∈ A, (if i ≠ j ∧ i ≠ l ∧ j ≠ l then la_cw H V a c t (z j)
          * la_F ζ q ε ((z i).1 - (z l).1)
          * inner ℝ (la_Bj H V a c t ε (z i) (z j) - la_Bj H V a c t ε (z l) (z j))
              (‖(z i).1 - (z l).1‖⁻¹ • ((z i).1 - (z l).1)) else 0) := by
  have h1 := gp_split A (fun j => la_cw H V a c t (z j))
    (fun i j => la_F ζ q ε ((z i).1 - (z j).1))
    (fun i j => la_Bj H V a c t ε (z i) (z j))
    (fun i j => ‖(z i).1 - (z j).1‖⁻¹ • ((z i).1 - (z j).1)) f α hα
  have hF : ∀ i l, (fun i j => la_F ζ q ε ((z i).1 - (z j).1)) l i
      = (fun i j => la_F ζ q ε ((z i).1 - (z j).1)) i l := by
    intro i l
    show la_F ζ q ε ((z l).1 - (z i).1) = la_F ζ q ε ((z i).1 - (z l).1)
    rw [show (z l).1 - (z i).1 = -((z i).1 - (z l).1) by abel, la_F_neg]
  have hn : ∀ i l, (fun i j => ‖(z i).1 - (z j).1‖⁻¹ • ((z i).1 - (z j).1)) l i
      = -(fun i j => ‖(z i).1 - (z j).1‖⁻¹ • ((z i).1 - (z j).1)) i l := by
    intro i l
    show ‖(z l).1 - (z i).1‖⁻¹ • ((z l).1 - (z i).1) = -(‖(z i).1 - (z l).1‖⁻¹ • ((z i).1 - (z l).1))
    rw [show (z l).1 - (z i).1 = -((z i).1 - (z l).1) by abel, norm_neg, smul_neg]
  have h2 := gp_sym A (fun j => la_cw H V a c t (z j))
    (fun i j => la_F ζ q ε ((z i).1 - (z j).1))
    (fun i j => la_Bj H V a c t ε (z i) (z j))
    (fun i j => ‖(z i).1 - (z j).1‖⁻¹ • ((z i).1 - (z j).1)) hF hn
  try simp only [] at h1 h2
  unfold la_GpS
  linarith

lemma relSize_nonneg {H : ℝ} (hH : 0 < H) (z z' : Phase) : 0 ≤ relSize H z z' := by
  unfold relSize
  have := div_nonneg (norm_nonneg ((z.1 - z'.1))) hH.le
  have := norm_nonneg (z.2 - z'.2)
  linarith

/-- Pointwise triple bound from `la_pair`, multiplied by `F_il ≥ 0`. -/
lemma tri_pt {ζ : ℝ → ℝ} {q ε H V a t Λ : ℝ} (hq : 0 ≤ q) (hε : 0 < ε) (hH : 0 < H)
    (hV : 0 < V) (hκ : |t - a| ≤ 3 * H) (c : Phase) (z : ι → Phase) (i l j : ι)
    (hT1 : i ≠ j → ‖la_T ε ((z i).1 - (z j).1)‖ ≤ Λ)
    (hT2 : l ≠ j → ‖la_T ε ((z l).1 - (z j).1)‖ ≤ Λ) :
    (if i ≠ j ∧ i ≠ l ∧ j ≠ l then 1 / 2 * (la_cw H V a c t (z j)
        * (la_cw H V a c t (z i) + la_cw H V a c t (z l)) * la_p ζ q ε (z i).1 (z l).1 (z j).1)
      else 0)
    - (if i ≠ j ∧ i ≠ l ∧ j ≠ l then 400 * Λ * (min (relSize H (z i) (z l)) V / V)
        * (la_ew H V a c t (z i) + la_ew H V a c t (z l)) * la_F ζ q ε ((z i).1 - (z l).1)
        * la_ew H V a c t (z j) else 0)
    - (if (i ≠ j ∧ i ≠ l ∧ j ≠ l) ∧ relSize H (z i) (z l) ≤ V then la_cw H V a c t (z j)
        * la_cw H V a c t (z l) * (la_F ζ q ε ((z i).1 - (z l).1)
          * ‖la_T ε ((z i).1 - (z j).1) - la_T ε ((z l).1 - (z j).1)‖
          * (‖(z i).2 - (z j).2‖ + ‖(z l).2 - (z j).2‖)) * (2 / V) else 0)
    ≤ (if i ≠ j ∧ i ≠ l ∧ j ≠ l then la_cw H V a c t (z j) * la_F ζ q ε ((z i).1 - (z l).1)
        * inner ℝ (la_Bj H V a c t ε (z i) (z j) - la_Bj H V a c t ε (z l) (z j))
          (‖(z i).1 - (z l).1‖⁻¹ • ((z i).1 - (z l).1)) else 0) := by
  by_cases h : i ≠ j ∧ i ≠ l ∧ j ≠ l
  · have hT1' := hT1 h.1
    have hT2' := hT2 h.2.2.symm
    set Ta := la_T ε ((z i).1 - (z j).1) with hTa
    set Tb := la_T ε ((z l).1 - (z j).1) with hTb
    set d := (z i).1 - (z l).1 with hd
    set n : Pos := ‖d‖⁻¹ • d with hn
    have hnn : ‖n‖ ≤ 1 := by
      by_cases hd0 : d = 0
      · rw [hn, hd0]; simp
      · rw [hn, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hd0)]
    have hp : 1 / 2 * la_cw H V a c t (z j) * (la_cw H V a c t (z i) + la_cw H V a c t (z l))
        * inner ℝ (Ta - Tb) n
        - 400 * Λ * (min (relSize H (z i) (z l)) V / V) * la_ew H V a c t (z j)
          * (la_ew H V a c t (z i) + la_ew H V a c t (z l))
        - (if relSize H (z i) (z l) ≤ V then 2 / V * la_cw H V a c t (z j) * la_cw H V a c t (z l)
            * ‖Ta - Tb‖ * (‖(z i).2 - (z j).2‖ + ‖(z l).2 - (z j).2‖) else 0)
      ≤ la_cw H V a c t (z j) * inner ℝ (la_cw H V a c t (z i) • Ta
            + inner ℝ Ta ((z i).2 - (z j).2) • la_grad 1 H V a c t (z i)
            - (la_cw H V a c t (z l) • Tb + inner ℝ Tb ((z l).2 - (z j).2)
              • la_grad 1 H V a c t (z l))) n :=
      la_pair H V a t c hH hV hκ (z i) (z l) (z j) Λ Ta Tb n hT1' hT2' hnn
    have hF := la_F_nonneg (ζ := ζ) (ε := ε) hq d
    have hpn : inner ℝ (Ta - Tb) n = inner ℝ (Ta - Tb) d / ‖d‖ := by
      rw [hn, real_inner_smul_right, div_eq_inv_mul]
    have hp_eq : la_p ζ q ε (z i).1 (z l).1 (z j).1 = la_F ζ q ε d * inner ℝ (Ta - Tb) n := by
      unfold la_p
      rw [hpn]
    have hBB : inner ℝ (la_Bj H V a c t ε (z i) (z j) - la_Bj H V a c t ε (z l) (z j)) n
        = inner ℝ (la_cw H V a c t (z i) • Ta + inner ℝ Ta ((z i).2 - (z j).2)
            • la_grad 1 H V a c t (z i) - (la_cw H V a c t (z l) • Tb
            + inner ℝ Tb ((z l).2 - (z j).2) • la_grad 1 H V a c t (z l))) n := by
      unfold la_Bj
      rfl
    simp only [if_pos h]
    rw [hp_eq, hBB]
    have key := mul_le_mul_of_nonneg_left hp hF
    by_cases hu : relSize H (z i) (z l) ≤ V
    · rw [if_pos ⟨h, hu⟩]
      rw [if_pos hu] at key
      nlinarith [key]
    · rw [if_neg (fun hh => hu hh.2)]
      rw [if_neg hu] at key
      nlinarith [key]
  · have h' : ¬ ((i ≠ j ∧ i ≠ l ∧ j ≠ l) ∧ relSize H (z i) (z l) ≤ V) := fun hh => h hh.1
    simp only [if_neg h, if_neg h']
    norm_num

/-- The symmetric triple sum equals `Pr`. -/
lemma tri_sym {ζ : ℝ → ℝ} (q ε H V a t : ℝ) (c : Phase) (z : ι → Phase) (A : Finset ι) :
    ∑ i ∈ A, ∑ l ∈ A, ∑ j ∈ A, (if i ≠ j ∧ i ≠ l ∧ j ≠ l then la_cw H V a c t (z j)
        * la_cw H V a c t (z l) * la_p ζ q ε (z i).1 (z l).1 (z j).1 else 0)
      = la_PrS ζ q ε H V a c t z A := by
  have hT : ∀ i l j, (if l ≠ j ∧ l ≠ i ∧ j ≠ i then la_cw H V a c t (z j)
        * la_cw H V a c t (z i) * la_p ζ q ε (z l).1 (z i).1 (z j).1 else 0)
      = (if i ≠ j ∧ i ≠ l ∧ j ≠ l then la_cw H V a c t (z j)
        * la_cw H V a c t (z i) * la_p ζ q ε (z i).1 (z l).1 (z j).1 else 0) := by
    intro i l j
    by_cases h : i ≠ j ∧ i ≠ l ∧ j ≠ l
    · rw [if_pos ((I3_swap i l j).mpr h), if_pos h, la_p_symm ζ q ε (z l).1 (z i).1 (z j).1]
    · rw [if_neg (fun hh => h ((I3_swap i l j).mp hh)), if_neg h]
  unfold la_PrS
  calc _ = ∑ i ∈ A, ∑ l ∈ A, ∑ j ∈ A, (if l ≠ j ∧ l ≠ i ∧ j ≠ i then la_cw H V a c t (z j)
        * la_cw H V a c t (z i) * la_p ζ q ε (z l).1 (z i).1 (z j).1 else 0) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun l _ =>
        Finset.sum_congr rfl (fun j _ => hT i l j)))

/-- The error sum of `d4` is at most `400 Λ m₁ 𝒟`. -/
lemma err_sum {ζ : ℝ → ℝ} {q ε H V a t Λ : ℝ} (hq : 0 ≤ q) (hH : 0 < H) (hV : 0 < V)
    (hΛ : 0 ≤ Λ) (c : Phase) (z : ι → Phase) (A : Finset ι) :
    ∑ i ∈ A, ∑ l ∈ A, ∑ j ∈ A, (if i ≠ j ∧ i ≠ l ∧ j ≠ l then 400 * Λ
        * (min (relSize H (z i) (z l)) V / V) * (la_ew H V a c t (z i) + la_ew H V a c t (z l))
        * la_F ζ q ε ((z i).1 - (z l).1) * la_ew H V a c t (z j) else 0)
      ≤ 400 * Λ * la_m1S H V a c t z A * la_DS ζ q ε H V a c t z A := by
  have hm : ∀ i l, 0 ≤ min (relSize H (z i) (z l)) V / V := by
    intro i l
    apply div_nonneg _ hV.le
    apply le_min _ hV.le
    exact relSize_nonneg hH _ _
  have hY : ∀ i l, 0 ≤ 400 * Λ * (min (relSize H (z i) (z l)) V / V)
      * (la_ew H V a c t (z i) + la_ew H V a c t (z l)) * la_F ζ q ε ((z i).1 - (z l).1) := by
    intro i l
    have h1 := la_ew_nonneg H V a c t (z i)
    have h2 := la_ew_nonneg H V a c t (z l)
    have h3 := la_F_nonneg (ζ := ζ) (ε := ε) hq ((z i).1 - (z l).1)
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hΛ) (hm i l))
      (add_nonneg h1 h2)) h3
  have hjl : ∀ i l, ∑ j ∈ A, (if i ≠ j ∧ i ≠ l ∧ j ≠ l then 400 * Λ
        * (min (relSize H (z i) (z l)) V / V) * (la_ew H V a c t (z i) + la_ew H V a c t (z l))
        * la_F ζ q ε ((z i).1 - (z l).1) * la_ew H V a c t (z j) else 0)
      ≤ (if i ≠ l then 400 * Λ * (min (relSize H (z i) (z l)) V / V)
        * (la_ew H V a c t (z i) + la_ew H V a c t (z l)) * la_F ζ q ε ((z i).1 - (z l).1)
        * la_m1S H V a c t z A else 0) := by
    intro i l
    have hA : ∑ j ∈ A, (if i ≠ j ∧ i ≠ l ∧ j ≠ l then 400 * Λ
        * (min (relSize H (z i) (z l)) V / V) * (la_ew H V a c t (z i) + la_ew H V a c t (z l))
        * la_F ζ q ε ((z i).1 - (z l).1) * la_ew H V a c t (z j) else 0)
        ≤ ∑ j ∈ A, (if i ≠ l then 400 * Λ * (min (relSize H (z i) (z l)) V / V)
          * (la_ew H V a c t (z i) + la_ew H V a c t (z l))
          * la_F ζ q ε ((z i).1 - (z l).1) * la_ew H V a c t (z j) else 0) := by
      refine Finset.sum_le_sum (fun j _ => ?_)
      by_cases h : i ≠ j ∧ i ≠ l ∧ j ≠ l
      · rw [if_pos h, if_pos h.2.1]
      · rw [if_neg h]
        split_ifs
        · exact mul_nonneg (hY i l) (la_ew_nonneg H V a c t (z j))
        · exact le_refl _
    refine hA.trans (le_of_eq ?_)
    by_cases hil : i ≠ l
    · simp only [if_pos hil]
      unfold la_m1S
      rw [Finset.mul_sum]
    · simp [hil]
  calc _ ≤ ∑ i ∈ A, ∑ l ∈ A, (if i ≠ l then 400 * Λ
          * (min (relSize H (z i) (z l)) V / V) * (la_ew H V a c t (z i) + la_ew H V a c t (z l))
          * la_F ζ q ε ((z i).1 - (z l).1) * la_m1S H V a c t z A else 0) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun l _ => hjl i l))
    _ = 400 * Λ * la_m1S H V a c t z A * la_DS ζ q ε H V a c t z A := by
        unfold la_DS
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        split_ifs <;> ring

/-- Estimate d4: the triple part, up to the error `400 Λ m₁ 𝒟` and the mixed terms. -/
lemma d4_tri {ζ : ℝ → ℝ} {q ε H V a t Λ : ℝ} (hq : 0 ≤ q) (hε : 0 < ε) (hH : 0 < H)
    (hV : 0 < V) (hκ : |t - a| ≤ 3 * H) (hΛ : 0 ≤ Λ) (c : Phase) (z : ι → Phase)
    (A : Finset ι)
    (hg : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → la_g ε ‖(z i).1 - (z j).1‖ ≤ Λ) :
    la_PrS ζ q ε H V a c t z A - 400 * Λ * la_m1S H V a c t z A * la_DS ζ q ε H V a c t z A
      - ∑ i ∈ A, ∑ l ∈ A, ∑ j ∈ A, (if (i ≠ j ∧ i ≠ l ∧ j ≠ l) ∧ relSize H (z i) (z l) ≤ V
          then la_cw H V a c t (z j) * la_cw H V a c t (z l) * (la_F ζ q ε ((z i).1 - (z l).1)
            * ‖la_T ε ((z i).1 - (z j).1) - la_T ε ((z l).1 - (z j).1)‖
            * (‖(z i).2 - (z j).2‖ + ‖(z l).2 - (z j).2‖)) * (2 / V) else 0)
      ≤ ∑ i ∈ A, ∑ l ∈ A, ∑ j ∈ A, (if i ≠ j ∧ i ≠ l ∧ j ≠ l then la_cw H V a c t (z j)
          * la_F ζ q ε ((z i).1 - (z l).1)
          * inner ℝ (la_Bj H V a c t ε (z i) (z j) - la_Bj H V a c t ε (z l) (z j))
            (‖(z i).1 - (z l).1‖⁻¹ • ((z i).1 - (z l).1)) else 0) := by
  have hsum := Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun l hl =>
    Finset.sum_le_sum (fun j hj => tri_pt (ζ := ζ) (Λ := Λ) hq hε hH hV hκ c z i l j
      (fun h => (la_T_norm_le hε _).trans (hg i hi j hj h))
      (fun h => (la_T_norm_le hε _).trans (hg l hl j hj h)))))
  simp only [Finset.sum_sub_distrib] at hsum
  have pw : ∀ i l j, (if i ≠ j ∧ i ≠ l ∧ j ≠ l then 1 / 2 * (la_cw H V a c t (z j)
        * (la_cw H V a c t (z i) + la_cw H V a c t (z l)) * la_p ζ q ε (z i).1 (z l).1 (z j).1)
      else 0)
      = 1 / 2 * (if i ≠ j ∧ i ≠ l ∧ j ≠ l then la_cw H V a c t (z j)
        * la_cw H V a c t (z i) * la_p ζ q ε (z i).1 (z l).1 (z j).1 else 0)
        + 1 / 2 * (if i ≠ j ∧ i ≠ l ∧ j ≠ l then la_cw H V a c t (z j)
        * la_cw H V a c t (z l) * la_p ζ q ε (z i).1 (z l).1 (z j).1 else 0) := by
    intro i l j
    split_ifs <;> ring
  have hX : ∑ i ∈ A, ∑ l ∈ A, ∑ j ∈ A, (if i ≠ j ∧ i ≠ l ∧ j ≠ l then 1 / 2 * (la_cw H V a c t (z j)
        * (la_cw H V a c t (z i) + la_cw H V a c t (z l)) * la_p ζ q ε (z i).1 (z l).1 (z j).1)
      else 0) = la_PrS ζ q ε H V a c t z A := by
    simp only [pw, Finset.sum_add_distrib]
    simp only [← Finset.mul_sum]
    rw [tri_sym q ε H V a t c z A]
    unfold la_PrS
    ring
  have hE := err_sum (ζ := ζ) (ε := ε) (a := a) (t := t) (H := H) (V := V) (Λ := Λ) hq hH hV hΛ c z A
  linarith [hsum, hX, hE]

end ChaosF.Proofs
