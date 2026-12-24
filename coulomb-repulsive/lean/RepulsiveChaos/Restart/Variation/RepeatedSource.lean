module

public import RepulsiveChaos.Restart.Repeated.Assembly
public import RepulsiveChaos.Restart.Variation.ImpulseMeas
public import RepulsiveChaos.Restart.Variation.Assembly.Measurable
public import RepulsiveChaos.Restart.Shell.Symm
public import RepulsiveChaos.Infra.Product
public import RepulsiveChaos.Likelihood.Identity
public import RepulsiveChaos.Likelihood.Outer.GradBounds
public import RepulsiveChaos.Likelihood.Stop

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Classical Finset
open scoped ENNReal

/-- Splitting a row over ordered pairs (`i` in the support `{a.1, a.2}`) into the two index sums. -/
lemma row_split_le {N : ℕ} (f : Fin N × Fin N → ℝ) (hf : ∀ a, 0 ≤ f a) (i : Fin N) :
    ∑ a ∈ univ.filter (fun a : Fin N × Fin N => i ∈ ({a.1, a.2} : Finset (Fin N))), f a ≤
      (∑ j, f (i, j)) + ∑ j, f (j, i) := by
  rw [Finset.sum_filter]
  have hpt : ∀ a : Fin N × Fin N, (if i ∈ ({a.1, a.2} : Finset (Fin N)) then f a else 0) ≤
      (if a.1 = i then f a else 0) + (if a.2 = i then f a else 0) := by
    intro a
    have ha := hf a
    simp only [Finset.mem_insert, Finset.mem_singleton]
    split_ifs <;> first | linarith | tauto
  refine (Finset.sum_le_sum fun a _ => hpt a).trans ?_
  rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have h1 : ∑ x : Fin N, ∑ y : Fin N, (if x = i then f (x, y) else 0) = ∑ j, f (i, j) := by
    rw [Finset.sum_comm]
    simp
  have h2 : ∑ x : Fin N, ∑ y : Fin N, (if y = i then f (x, y) else 0) = ∑ j, f (j, i) := by
    simp
  rw [h1, h2]

/-- Restricted double sum over a retained list, written as a sum over all index pairs. -/
lemma sum_S0_eq {N : ℕ} (S₀ : Finset (Fin N)) (F : Fin N → Fin N → ℝ) :
    ∑ i ∈ S₀, ∑ j ∈ S₀.filter (fun j => j ≠ i), F i j =
      ∑ i : Fin N, ∑ j : Fin N, (if i ∈ S₀ ∧ j ∈ S₀ ∧ j ≠ i then F i j else 0) := by
  simp only [Finset.sum_filter]
  rw [← Finset.sum_subset (Finset.subset_univ S₀) (fun i _ hi => by simp [hi])]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [← Finset.sum_subset (Finset.subset_univ S₀) (fun j _ hj => by simp [hj])]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  simp [hi, hj]

/-- One restricted row over a retained list with a fixed centre `i ∈ S₀`. -/
lemma sum_row_eq {N : ℕ} (S₀ : Finset (Fin N)) (i : Fin N) (hi : i ∈ S₀) (F : Fin N → ℝ) :
    ∑ j : Fin N, (if i ∈ S₀ ∧ j ∈ S₀ ∧ j ≠ i then F j else 0) =
      ∑ j ∈ S₀.filter (fun j => j ≠ i), F j := by
  rw [Finset.sum_filter]
  rw [← Finset.sum_subset (Finset.subset_univ S₀) (fun j _ hj => by simp [hj])]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  simp [hi, hj]

/-- (VT10) Correction 2026-12-24 (auditor, accepted): the factor `p` multiplies the row cap, not the mean (`disjoint_tuple_test`: `≤ 2e m + 2 n d J`, `n ~ p`; paper: `Dσ²+R+τD/R ≪ pD` and incident sum `≪ D`);
the constants `Cr, Kr` of the row hypothesis are INPUTS.
The repeated source `k = j` by the disjoint tuple test (`disjoint_tuple_test`, tuples `{i,j}`, `d = 2`, `n = a₀ p`; the tuple kernel `(U/ell) I ‖clip A_ij‖` depends only on `Z i, Z j`,
its total mean is `≤ N²∫∫` which RS6 bounds; the row cap `J` comes from VT1 and `‖clip‖ ≤ ell + 2 B D²`; weights `w = 1` on pairs of `S₀`). -/
theorem repeated_source_sum (δ σ T pad Cdata cdata Csh a₀ ball B : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (ha₀ : 0 < a₀)
    (hCsh : 0 < Csh) (hball : 4 ≤ ball) (hB : 0 < B) (Cr : ℝ) (Kr : ℕ) (hCr : 0 < Cr) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (b : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ b sh →
      ∀ a : ℝ, a ∈ Icc 0 T → b ∈ Icc a T → b-a ≤ spacingD N → ∀ back : Bool,
      ∃ G : Set (Config N), SampleGood δ a₀ 1 (productLaw f b N) G ∧ ∀ Z ∈ G,
        ∀ S₀ : Finset (Fin N),
          (∀ i ∈ S₀, (∑ j ∈ S₀.filter (fun j => j ≠ i), shellVisit δ N late sh.r ball φ b (Z i) (Z j)) ≤
            Cr*logScale N^Kr*(1+shellMass δ N late sh.r)) →
          (∑ i ∈ S₀, ∑ j ∈ S₀.filter (fun j => j ≠ i),
            (shellU δ N sh.r/shellEll δ N late sh.r)*shellVisit δ N late sh.r ball φ b (Z i) (Z j)*
              ‖clipImpulse (shellEll δ N late sh.r) (B*(spacingD N)^2)
                (impulseAtEnd δ σ N back f φ a b (Z i) (Z j))‖) ≤
            C*logScale N^K*((spacingD N*(lagEnd δ N late)^2+radiusR δ N+
              avgTau δ N*spacingD N/radiusR δ N)+
              likelihoodScale δ N*(shellU δ N sh.r/shellEll δ N late sh.r*(1+shellMass δ N late sh.r)*(shellEll δ N late sh.r+B*(spacingD N)^2))) := by
  obtain ⟨C1, hC1, K1, N1, hRS⟩ :=
    repeated_source_mass_assembly δ σ T pad Cdata cdata Csh ball B hδ hδ' hσ hσ' hCsh (by linarith) hB
  obtain ⟨B₁, hB₁, N2, hV⟩ :=
    shell_visit_and_primitive_bound δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh ball hball
  obtain ⟨Nm, hm⟩ := VariationAssembly.shell_visit_measurable δ σ T pad Cdata cdata Csh
    hδ hδ' hσ hσ' hCsh ball
  refine ⟨2 * Real.exp 1 * C1 + 16 * (a₀ + 1) * Cr,
    add_pos (mul_pos (mul_pos two_pos (Real.exp_pos 1)) hC1)
      (mul_pos (mul_pos (by norm_num) (by linarith)) hCr),
    max K1 Kr, max N1 (max N2 Nm), ?_⟩
  intro N f φ b late sh hN hS a ha hb hD back
  obtain ⟨hN1, hN2', hNm⟩ : N1 ≤ N ∧ N2 ≤ N ∧ Nm ≤ N := by
    simpa only [max_le_iff] using hN
  have hf := hS.data
  have hφ := hS.flow.1
  have hT0 : 0 < T := hf.T_pos
  have hP : 0 < pad := hf.pad_pos
  have hN2 : 2 ≤ N := hS.two_le
  have hNat1 : 1 ≤ N := by omega
  have hNpos : (1:ℝ) ≤ N := by exact_mod_cast hNat1
  have hN0 : (0:ℝ) < N := by linarith
  have hL : 1 ≤ logScale N := outer_logScale_one_le hN2
  have hL0 : 0 ≤ logScale N ^ (max K1 Kr) := pow_nonneg (by linarith) _
  have hLK1 : logScale N ^ K1 ≤ logScale N ^ (max K1 Kr) := pow_le_pow_right₀ hL (le_max_left _ _)
  have hLKr : logScale N ^ Kr ≤ logScale N ^ (max K1 Kr) := pow_le_pow_right₀ hL (le_max_right _ _)
  have htw_a : a ∈ paddedWindow T pad := ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hab : a ≤ b := hb.1
  have htw_b : b ∈ paddedWindow T pad := ⟨by linarith [ha.1, hb.1], by linarith [hb.2]⟩
  have : IsProbabilityMeasure (markLaw f b) := (markLaw_facts hf b htw_b).1
  have hLpos : 0 < lagEnd δ N late := (lag_facts hδ hNat1 late).2.2.2.1
  have hr0 : 0 < sh.r := hS.valid.1
  have hell : 0 < shellEll δ N late sh.r := div_pos hr0 hLpos
  have hU0 : 0 ≤ shellU δ N sh.r := by
    unfold shellU charge
    exact div_nonneg (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N)) hr0.le) (sq_nonneg _)
  have hBD : 0 ≤ B*(spacingD N)^2 := mul_nonneg hB.le (sq_nonneg _)
  have hq0 : 0 ≤ shellU δ N sh.r / shellEll δ N late sh.r := div_nonneg hU0 hell.le
  have hm0 : 0 ≤ shellMass δ N late sh.r := shell_mass_nonneg δ N late sh.r
  have hε : 0 < coreRadius δ N := by unfold coreRadius; exact Real.rpow_pos_of_pos hN0 _
  have hσ1 : σ < 1 := by linarith
  have hLS : 1 ≤ likelihoodScale δ N := by
    unfold likelihoodScale; exact Real.one_le_rpow hNpos (by linarith)
  have hLS0 : 0 < likelihoodScale δ N := by linarith
  -- pointwise objects
  obtain ⟨Tf, hTf⟩ : ∃ Tf : Phase → Phase → ℝ, ∀ z z', Tf z z' =
      (shellU δ N sh.r / shellEll δ N late sh.r) * shellVisit δ N late sh.r ball φ b z z' *
        ‖clipImpulse (shellEll δ N late sh.r) (B*(spacingD N)^2)
          (impulseAtEnd δ σ N back f φ a b z z')‖ := ⟨_, fun _ _ => rfl⟩
  have hI0 : ∀ z z', 0 ≤ shellVisit δ N late sh.r ball φ b z z' ∧
      shellVisit δ N late sh.r ball φ b z z' ≤ B₁ := fun z z' =>
    ⟨(hV N f φ b late sh hN2' hS z z').1, (hV N f φ b late sh hN2' hS z z').2.1⟩
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℝ, c1 = (shellU δ N sh.r / shellEll δ N late sh.r) *
      (shellEll δ N late sh.r + 2*(B*(spacingD N)^2)) := ⟨_, rfl⟩
  have hc1_0 : 0 ≤ c1 := by
    rw [hc1]; exact mul_nonneg hq0 (by linarith)
  have hTf0 : ∀ z z', 0 ≤ Tf z z' := by
    intro z z'
    rw [hTf]
    exact mul_nonneg (mul_nonneg hq0 (hI0 z z').1) (norm_nonneg _)
  have hTfle : ∀ z z', Tf z z' ≤ c1 * shellVisit δ N late sh.r ball φ b z z' := by
    intro z z'
    rw [hTf, hc1]
    have hn := clip_norm_le_ell (shellEll δ N late sh.r) (B*(spacingD N)^2) hell.le hBD
      (impulseAtEnd δ σ N back f φ a b z z')
    have hI := (hI0 z z').1
    calc (shellU δ N sh.r / shellEll δ N late sh.r) * shellVisit δ N late sh.r ball φ b z z' *
          ‖clipImpulse (shellEll δ N late sh.r) (B*(spacingD N)^2)
            (impulseAtEnd δ σ N back f φ a b z z')‖
        ≤ (shellU δ N sh.r / shellEll δ N late sh.r) * shellVisit δ N late sh.r ball φ b z z' *
          (shellEll δ N late sh.r + 2*(B*(spacingD N)^2)) :=
          mul_le_mul_of_nonneg_left hn (mul_nonneg hq0 hI)
      _ = (shellU δ N sh.r / shellEll δ N late sh.r) * (shellEll δ N late sh.r + 2*(B*(spacingD N)^2)) *
          shellVisit δ N late sh.r ball φ b z z' := by ring
  have hTfB : ∀ z z', Tf z z' ≤ c1 * B₁ := fun z z' =>
    (hTfle z z').trans (mul_le_mul_of_nonneg_left (hI0 z z').2 hc1_0)
  -- measurability
  have hImp : Measurable (Function.uncurry fun z z' : Phase =>
      impulseAtEnd δ σ N back f φ a b z z') :=
    impulse_uncurry_measurable hf hφ δ σ N hε hσ hσ1 htw_a htw_b hab back
  have hIm : Measurable (fun p : Phase × Phase => shellVisit δ N late sh.r ball φ b p.1 p.2) :=
    hm N f φ b late sh hNm hS
  have hTfm : Measurable (Function.uncurry Tf) := by
    have hnorm : Measurable (fun p : Phase × Phase => ‖clipImpulse (shellEll δ N late sh.r)
        (B*(spacingD N)^2) (impulseAtEnd δ σ N back f φ a b p.1 p.2)‖) :=
      (clip_norm_measurable _ _).comp hImp
    have hfun : Function.uncurry Tf = fun p : Phase × Phase =>
        (shellU δ N sh.r / shellEll δ N late sh.r) * shellVisit δ N late sh.r ball φ b p.1 p.2 *
          ‖clipImpulse (shellEll δ N late sh.r) (B*(spacingD N)^2)
            (impulseAtEnd δ σ N back f φ a b p.1 p.2)‖ := by
      funext p
      exact hTf p.1 p.2
    rw [hfun]
    exact (hIm.const_mul _).mul hnorm
  -- tuples
  obtain ⟨Tt, hTtdef⟩ : ∃ Tt : Fin N × Fin N → (Fin N → Phase) → ℝ, ∀ p Z,
      Tt p Z = if p.1 = p.2 then (0:ℝ) else Tf (Z p.1) (Z p.2) := ⟨_, fun _ _ => rfl⟩
  have hTtm : ∀ p : Fin N × Fin N, Measurable (Tt p) := by
    intro p
    by_cases hp : p.1 = p.2
    · have : Tt p = fun _ => (0:ℝ) := by
        funext Z; rw [hTtdef, if_pos hp]
      rw [this]; exact measurable_const
    · have : Tt p = fun Z : Fin N → Phase => Tf (Z p.1) (Z p.2) := by
        funext Z; rw [hTtdef, if_neg hp]
      rw [this]
      have hpair : Measurable (fun Z : Fin N → Phase => (Z p.1, Z p.2)) :=
        (measurable_pi_apply p.1).prodMk (measurable_pi_apply p.2)
      have h := hTfm.comp hpair
      exact h
  have hTt0 : ∀ p Z, 0 ≤ Tt p Z := by
    intro p Z
    rw [hTtdef]
    split_ifs
    · exact le_rfl
    · exact hTf0 _ _
  have hTtint : ∀ p, Integrable (Tt p) (Measure.pi fun _ : Fin N => markLaw f b) := by
    intro p
    refine Integrable.of_bound (hTtm p).aestronglyMeasurable (c1*B₁) (ae_of_all _ fun Z => ?_)
    rw [Real.norm_of_nonneg (hTt0 p Z), hTtdef]
    split_ifs
    · exact mul_nonneg hc1_0 hB₁.le
    · exact hTfB _ _
  have hTtdep : ∀ p (Z Z' : Fin N → Phase), (∀ i ∈ ({p.1, p.2} : Finset (Fin N)), Z i = Z' i) →
      Tt p Z = Tt p Z' := by
    intro p Z Z' h
    have h1 := h p.1 (by simp)
    have h2 := h p.2 (by simp)
    rw [hTtdef, hTtdef, h1, h2]
  have hcard : ∀ p : Fin N × Fin N, ({p.1, p.2} : Finset (Fin N)).card ≤ 2 :=
    fun p => Finset.card_le_two
  -- the sample size of the tuple test
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌈a₀ * likelihoodScale δ N⌉₊ := ⟨_, rfl⟩
  have hn1 : 1 ≤ n := by rw [hn]; exact Nat.ceil_pos.2 (mul_pos ha₀ hLS0)
  have hna : a₀ * likelihoodScale δ N ≤ (n:ℝ) := by rw [hn]; exact Nat.le_ceil _
  have hnle : (n:ℝ) ≤ (a₀+1) * likelihoodScale δ N := by
    have h := Nat.ceil_lt_add_one (mul_nonneg ha₀.le hLS0.le)
    rw [← hn] at h
    nlinarith
  obtain ⟨G, hGm, hGp, hG⟩ := disjoint_tuple_test (markLaw f b) (N := N) (d := 2) (n := n)
    (by norm_num) hn1 (fun p : Fin N × Fin N => ({p.1, p.2} : Finset (Fin N))) hcard Tt hTtm hTt0
    hTtint hTtdep
  refine ⟨G, ⟨hGm, ?_⟩, ?_⟩
  · change productLaw f b N Gᶜ ≤ ENNReal.ofReal (1*Real.exp (-a₀*likelihoodScale δ N))
    rw [(markLaw_facts hf b htw_b).2 N]
    refine le_trans hGp (ENNReal.ofReal_le_ofReal ?_)
    rw [one_mul]
    exact Real.exp_le_exp.2 (by linarith)
  intro Z hZ S₀ hrow
  obtain ⟨w, hw⟩ : ∃ w : Fin N × Fin N → ℝ, ∀ p, w p = if p.1 ∈ S₀ ∧ p.2 ∈ S₀ then 1 else 0 :=
    ⟨_, fun _ => rfl⟩
  have hw01 : ∀ p, 0 ≤ w p ∧ w p ≤ 1 := by
    intro p; rw [hw]; split_ifs <;> norm_num
  have hm0' : 0 ≤ shellMass δ N late sh.r := hm0
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = Cr*logScale N^Kr*(1+shellMass δ N late sh.r) := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by
    rw [hR]; exact mul_nonneg (mul_nonneg hCr.le (pow_nonneg (by linarith) _)) (by linarith)
  obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = 2 * c1 * R := ⟨_, rfl⟩
  have hJ0 : 0 ≤ J := by rw [hJ]; exact mul_nonneg (mul_nonneg (by norm_num) hc1_0) hR0
  -- restricted row bounds
  have hrow_i : ∀ i ∈ S₀, ∑ j : Fin N, (if i ∈ S₀ ∧ j ∈ S₀ ∧ j ≠ i then
      shellVisit δ N late sh.r ball φ b (Z i) (Z j) else 0) ≤ R := by
    intro i hi
    rw [sum_row_eq S₀ i hi (fun j => shellVisit δ N late sh.r ball φ b (Z i) (Z j)), hR]
    exact hrow i hi
  have hrowJ : ∀ i : Fin N, ∑ a ∈ univ.filter (fun a : Fin N × Fin N => i ∈ ({a.1, a.2} : Finset (Fin N))),
      w a * Tt a Z ≤ J := by
    intro i
    have hnn : ∀ a : Fin N × Fin N, 0 ≤ w a * Tt a Z := fun a =>
      mul_nonneg (hw01 a).1 (hTt0 a Z)
    refine (row_split_le (fun a => w a * Tt a Z) hnn i).trans ?_
    have hA : ∀ j : Fin N, w (i,j) * Tt (i,j) Z ≤ c1 * (if i ∈ S₀ ∧ j ∈ S₀ ∧ j ≠ i then
        shellVisit δ N late sh.r ball φ b (Z i) (Z j) else 0) := by
      intro j
      by_cases h1 : i ∈ S₀ ∧ j ∈ S₀ ∧ j ≠ i
      · obtain ⟨a1, a2, a3⟩ := h1
        have hw1 : w (i,j) = 1 := by rw [hw]; simp [a1, a2]
        have ht : Tt (i,j) Z = Tf (Z i) (Z j) := by
          rw [hTtdef, if_neg (Ne.symm a3)]
        rw [hw1, ht, if_pos ⟨a1, a2, a3⟩, one_mul]
        exact hTfle (Z i) (Z j)
      · by_cases h2 : i ∈ S₀ ∧ j ∈ S₀
        · have hij : i = j := by
            by_contra hne
            exact h1 ⟨h2.1, h2.2, fun e => hne e.symm⟩
          subst hij
          rw [hTtdef, if_pos rfl, mul_zero, if_neg h1, mul_zero]
        · have hw0 : w (i,j) = 0 := by rw [hw]; simp [h2]
          rw [hw0, zero_mul, if_neg h1, mul_zero]
    have hB' : ∀ j : Fin N, w (j,i) * Tt (j,i) Z ≤ c1 * (if i ∈ S₀ ∧ j ∈ S₀ ∧ j ≠ i then
        shellVisit δ N late sh.r ball φ b (Z i) (Z j) else 0) := by
      intro j
      by_cases h1 : i ∈ S₀ ∧ j ∈ S₀ ∧ j ≠ i
      · obtain ⟨a1, a2, a3⟩ := h1
        have hw1 : w (j,i) = 1 := by rw [hw]; simp [a1, a2]
        have ht : Tt (j,i) Z = Tf (Z j) (Z i) := by
          rw [hTtdef, if_neg a3]
        rw [hw1, ht, if_pos ⟨a1, a2, a3⟩, one_mul]
        have h := hTfle (Z j) (Z i)
        rw [shellVisit_symm δ N late sh.r ball φ b (Z j) (Z i)] at h
        exact h
      · by_cases h2 : i ∈ S₀ ∧ j ∈ S₀
        · have hij : j = i := by
            by_contra hne
            exact h1 ⟨h2.1, h2.2, hne⟩
          subst hij
          rw [hTtdef, if_pos rfl, mul_zero, if_neg h1, mul_zero]
        · have hw0 : w (j,i) = 0 := by
            rw [hw, if_neg (fun h => h2 ⟨h.2, h.1⟩)]
          rw [hw0, zero_mul, if_neg h1, mul_zero]
    have hsA : ∑ j : Fin N, w (i,j) * Tt (i,j) Z ≤ c1 * ∑ j : Fin N, (if i ∈ S₀ ∧ j ∈ S₀ ∧ j ≠ i then
        shellVisit δ N late sh.r ball φ b (Z i) (Z j) else 0) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => hA j
    have hsB : ∑ j : Fin N, w (j,i) * Tt (j,i) Z ≤ c1 * ∑ j : Fin N, (if i ∈ S₀ ∧ j ∈ S₀ ∧ j ≠ i then
        shellVisit δ N late sh.r ball φ b (Z i) (Z j) else 0) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => hB' j
    have hsum_le : ∑ j : Fin N, (if i ∈ S₀ ∧ j ∈ S₀ ∧ j ≠ i then
        shellVisit δ N late sh.r ball φ b (Z i) (Z j) else 0) ≤ R := by
      by_cases hi : i ∈ S₀
      · exact hrow_i i hi
      · have : ∑ j : Fin N, (if i ∈ S₀ ∧ j ∈ S₀ ∧ j ≠ i then
            shellVisit δ N late sh.r ball φ b (Z i) (Z j) else 0) = 0 := by
          simp [hi]
        rw [this]; exact hR0
    have hcR : c1 * ∑ j : Fin N, (if i ∈ S₀ ∧ j ∈ S₀ ∧ j ≠ i then
        shellVisit δ N late sh.r ball φ b (Z i) (Z j) else 0) ≤ c1 * R :=
      mul_le_mul_of_nonneg_left hsum_le hc1_0
    rw [hJ]
    linarith
  have hdisj := hG Z hZ w hw01 J hJ0 hrowJ
  -- identification of the left side with the restricted sum
  have hLHS : ∑ a : Fin N × Fin N, w a * Tt a Z = ∑ i ∈ S₀, ∑ j ∈ S₀.filter (fun j => j ≠ i), Tf (Z i) (Z j) := by
    rw [Fintype.sum_prod_type, sum_S0_eq S₀ (fun i j => Tf (Z i) (Z j))]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    simp only [hw, hTtdef]
    by_cases h1 : i ∈ S₀ ∧ j ∈ S₀ ∧ j ≠ i
    · obtain ⟨a1, a2, a3⟩ := h1
      simp [a1, a2, a3, Ne.symm a3]
    · by_cases h2 : i ∈ S₀ ∧ j ∈ S₀
      · have hij : i = j := by
          by_contra hne
          exact h1 ⟨h2.1, h2.2, fun e => hne e.symm⟩
        subst hij
        simp [h2]
      · simp [h2, h1]
  have hTgtL : (∑ i ∈ S₀, ∑ j ∈ S₀.filter (fun j => j ≠ i),
      (shellU δ N sh.r/shellEll δ N late sh.r)*shellVisit δ N late sh.r ball φ b (Z i) (Z j)*
        ‖clipImpulse (shellEll δ N late sh.r) (B*(spacingD N)^2)
          (impulseAtEnd δ σ N back f φ a b (Z i) (Z j))‖) =
      ∑ i ∈ S₀, ∑ j ∈ S₀.filter (fun j => j ≠ i), Tf (Z i) (Z j) := by
    simp only [hTf]
  -- the mean of the tuples
  have hM0 : 0 ≤ ∫ z, ∫ z', Tf z z' ∂markLaw f b ∂markLaw f b :=
    integral_nonneg fun z => integral_nonneg fun z' => hTf0 z z'
  have hterm : ∀ p : Fin N × Fin N,
      ∫ Z, Tt p Z ∂(Measure.pi fun _ : Fin N => markLaw f b) ≤
        ∫ z, ∫ z', Tf z z' ∂markLaw f b ∂markLaw f b := by
    intro p
    by_cases hp : p.1 = p.2
    · have hz : Tt p = fun _ => (0:ℝ) := by
        funext Z; rw [hTtdef, if_pos hp]
      rw [hz, integral_zero]; exact hM0
    · have hfun : ∀ Z, Tt p Z = Tf (Z p.1) (Z p.2) := fun Z => by rw [hTtdef, if_neg hp]
      simp only [hfun]
      refine le_of_eq (CoulombCutoff.integral_pi_pair (markLaw f b) hp Tf hTfm (c1*B₁) ?_)
      intro x y
      rw [abs_of_nonneg (hTf0 x y)]
      exact hTfB x y
  have hmsum : ∑ p : Fin N × Fin N, ∫ Z, Tt p Z ∂(Measure.pi fun _ : Fin N => markLaw f b) ≤
      (N:ℝ)^2 * ∫ z, ∫ z', Tf z z' ∂markLaw f b ∂markLaw f b := by
    calc ∑ p : Fin N × Fin N, ∫ Z, Tt p Z ∂(Measure.pi fun _ : Fin N => markLaw f b)
        ≤ ∑ _p : Fin N × Fin N, ∫ z, ∫ z', Tf z z' ∂markLaw f b ∂markLaw f b :=
          Finset.sum_le_sum fun p _ => hterm p
      _ = (N:ℝ)^2 * ∫ z, ∫ z', Tf z z' ∂markLaw f b ∂markLaw f b := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  -- the mass bound from the repeated-source mass assembly
  have hRS' := hRS f hf φ hS.flow N hN1 hN2 a b ha hb hD back late sh hS.valid
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = spacingD N*(lagEnd δ N late)^2+radiusR δ N+
      avgTau δ N*spacingD N/radiusR δ N := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = likelihoodScale δ N*(shellU δ N sh.r/shellEll δ N late sh.r*
      (1+shellMass δ N late sh.r)*(shellEll δ N late sh.r+B*(spacingD N)^2)) := ⟨_, rfl⟩
  have hRSM : (N:ℝ)^2 * ∫ z, ∫ z', Tf z z' ∂markLaw f b ∂markLaw f b ≤
      C1 * logScale N ^ K1 * X := by
    rw [hX]
    simp only [hTf]
    exact hRS'
  have hX0 : 0 ≤ X := by
    rw [hX]; unfold spacingD radiusR avgTau; positivity
  have hY0 : 0 ≤ Y := by
    rw [hY]
    exact mul_nonneg hLS0.le (mul_nonneg (mul_nonneg hq0 (by linarith)) (by linarith))
  have hmL : ∑ p : Fin N × Fin N, ∫ Z, Tt p Z ∂(Measure.pi fun _ : Fin N => markLaw f b) ≤
      C1 * logScale N ^ (max K1 Kr) * X :=
    hmsum.trans (hRSM.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLK1 hC1.le) hX0))
  -- the row cap term
  have hQ : c1 ≤ 2 * ((shellU δ N sh.r / shellEll δ N late sh.r) * (shellEll δ N late sh.r + B*(spacingD N)^2)) := by
    rw [hc1]; nlinarith [mul_nonneg hq0 hell.le]
  have hRle : R ≤ Cr * logScale N ^ (max K1 Kr) * (1 + shellMass δ N late sh.r) := by
    rw [hR]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLKr hCr.le) (by linarith)
  have hA1 : 0 ≤ (a₀+1) * likelihoodScale δ N := mul_nonneg (by linarith) hLS0.le
  have hstep : (n:ℝ) * (c1 * R) ≤ ((a₀+1) * likelihoodScale δ N) *
      (2 * ((shellU δ N sh.r / shellEll δ N late sh.r) * (shellEll δ N late sh.r + B*(spacingD N)^2)) *
        (Cr * logScale N ^ (max K1 Kr) * (1 + shellMass δ N late sh.r))) := by
    have h1 : (n:ℝ) * (c1 * R) ≤ ((a₀+1) * likelihoodScale δ N) * (c1 * R) :=
      mul_le_mul_of_nonneg_right hnle (mul_nonneg hc1_0 hR0)
    have h2 : ((a₀+1) * likelihoodScale δ N) * (c1 * R) ≤
        ((a₀+1) * likelihoodScale δ N) * ((2 * ((shellU δ N sh.r / shellEll δ N late sh.r) *
          (shellEll δ N late sh.r + B*(spacingD N)^2))) * R) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQ hR0) hA1
    have h3 : ((a₀+1) * likelihoodScale δ N) * ((2 * ((shellU δ N sh.r / shellEll δ N late sh.r) *
          (shellEll δ N late sh.r + B*(spacingD N)^2))) * R) ≤
        ((a₀+1) * likelihoodScale δ N) * ((2 * ((shellU δ N sh.r / shellEll δ N late sh.r) *
          (shellEll δ N late sh.r + B*(spacingD N)^2))) *
          (Cr * logScale N ^ (max K1 Kr) * (1 + shellMass δ N late sh.r))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRle (by
        have := mul_nonneg hq0 (show (0:ℝ) ≤ shellEll δ N late sh.r + B*(spacingD N)^2 by linarith)
        linarith)) hA1
    linarith
  have hnJ : 2 * (n:ℝ) * ((2:ℕ):ℝ) * J ≤ 16*(a₀+1)*Cr*logScale N ^ (max K1 Kr) * Y := by
    rw [hY, hJ]
    push_cast
    calc 2 * (n:ℝ) * 2 * (2 * c1 * R) = 8 * ((n:ℝ) * (c1 * R)) := by ring
      _ ≤ 8 * (((a₀+1) * likelihoodScale δ N) *
          (2 * ((shellU δ N sh.r / shellEll δ N late sh.r) * (shellEll δ N late sh.r + B*(spacingD N)^2)) *
          (Cr * logScale N ^ (max K1 Kr) * (1 + shellMass δ N late sh.r)))) := by linarith
      _ = 16*(a₀+1)*Cr*logScale N ^ (max K1 Kr) * (likelihoodScale δ N *
          (shellU δ N sh.r / shellEll δ N late sh.r * (1 + shellMass δ N late sh.r) *
            (shellEll δ N late sh.r + B*(spacingD N)^2))) := by ring
  -- assembling the bound
  have hbound : ∑ i ∈ S₀, ∑ j ∈ S₀.filter (fun j => j ≠ i), Tf (Z i) (Z j) ≤
      2 * Real.exp 1 * (∑ p : Fin N × Fin N, ∫ Z, Tt p Z ∂(Measure.pi fun _ : Fin N => markLaw f b)) +
        2 * (n:ℝ) * ((2:ℕ):ℝ) * J := by
    rw [← hLHS]
    exact hdisj
  rw [hTgtL, ← hX, ← hY]
  have e1 := mul_le_mul_of_nonneg_left hmL (by positivity : (0:ℝ) ≤ 2 * Real.exp 1)
  have hsplit : (2 * Real.exp 1 * C1 + 16 * (a₀ + 1) * Cr) * logScale N ^ (max K1 Kr) * (X + Y) =
      2 * Real.exp 1 * (C1 * logScale N ^ (max K1 Kr) * X) +
        16 * (a₀ + 1) * Cr * logScale N ^ (max K1 Kr) * Y +
        (2 * Real.exp 1 * C1 * logScale N ^ (max K1 Kr) * Y +
          16 * (a₀ + 1) * Cr * logScale N ^ (max K1 Kr) * X) := by ring
  have h1 : 0 ≤ 2 * Real.exp 1 * C1 * logScale N ^ (max K1 Kr) * Y :=
    mul_nonneg (mul_nonneg (by positivity) hC1.le |> fun h => mul_nonneg h hL0) hY0
  have h2 : 0 ≤ 16 * (a₀ + 1) * Cr * logScale N ^ (max K1 Kr) * X :=
    mul_nonneg (mul_nonneg (by linarith) hCr.le |> fun h => mul_nonneg h hL0) hX0
  rw [hsplit]
  linarith [hbound, e1, hnJ, h1, h2]

end RepulsiveChaos
