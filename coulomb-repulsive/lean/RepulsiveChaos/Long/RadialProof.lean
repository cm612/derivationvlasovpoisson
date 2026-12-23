module

public import RepulsiveChaos.Long.Observations
public import RepulsiveChaos.Long.ForceBounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Algebra.Monoid

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal
open Real InnerProductSpace
open Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem contOn_finset_sum_gen {ι : Type*} (s : Finset ι) (f : ι → ℝ → E) (S : Set ℝ)
    (h : ∀ j, ContinuousOn (f j) S) : ContinuousOn (fun t => ∑ j ∈ s, f j t) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuousOn_const
  | @insert a s ha ih => simp only [Finset.sum_insert ha]; exact (h a).add ih

section Link

variable {n : ℕ}

theorem dimAccel_continuousOn (p : StressParams) (hs : 0 < p.sigma) (a : StressPaths n)
    (hf : ∀ t ∈ Icc 0 p.T, ∀ i, a.f t i = 0)
    (hx : ∀ i, ContinuousOn (fun t => a.x t i) (Icc 0 p.T))
    (hd : ∀ t ∈ Icc 0 p.T, ∀ i j, i ≠ j → 0 < relR a t i j) (i : Fin n) :
    ContinuousOn (fun t => dimAccel p a t i) (Icc 0 p.T) := by
  have hcongr : ∀ t ∈ Icc 0 p.T, dimAccel p a t i
      = p.lam • ∑ j, radF p.sigma (a.x t i - a.x t j) :=
    fun t ht => dimAccel_eq_sum p hs a t i (hf t ht i)
  refine ContinuousOn.congr ?_ hcongr
  have hterm : ∀ j, ContinuousOn (fun t => radF p.sigma (a.x t i - a.x t j)) (Icc 0 p.T) := by
    intro j
    by_cases hij : i = j
    · subst hij
      have : (fun t => radF p.sigma (a.x t i - a.x t i)) = fun _ => (0:Pos) := by
        funext t
        simp [radF]
      rw [this]
      exact continuousOn_const
    · intro t ht
      have hne : a.x t i - a.x t j ≠ 0 := by
        intro h
        have h1 := hd t ht i j hij
        unfold relR relX at h1
        rw [h, norm_zero] at h1
        exact lt_irrefl _ h1
      have hsub : ContinuousWithinAt (fun t => a.x t i - a.x t j) (Icc 0 p.T) t :=
        (hx i t ht).sub (hx j t ht)
      have hg : ContinuousAt (radF p.sigma) (a.x t i - a.x t j) :=
        radF_continuousAt p.sigma hs _ hne
      exact ContinuousAt.comp_continuousWithinAt (f := fun t => a.x t i - a.x t j) hg hsub
  have hsum : ContinuousOn (fun t => ∑ j, radF p.sigma (a.x t i - a.x t j)) (Icc 0 p.T) :=
    contOn_finset_sum_gen Finset.univ (fun j t => radF p.sigma (a.x t i - a.x t j)) _ hterm
  exact hsum.const_smul p.lam

theorem vel_hasDerivAt (p : StressParams) (hs : 0 < p.sigma) (a : StressPaths n) (i : Fin n)
    (t0 : ℝ) (ht0 : t0 ∈ Ioo 0 p.T)
    (hf : ∀ t ∈ Icc 0 p.T, ∀ i, a.f t i = 0)
    (hx : ∀ i, ContinuousOn (fun t => a.x t i) (Icc 0 p.T))
    (hd : ∀ t ∈ Icc 0 p.T, ∀ i j, i ≠ j → 0 < relR a t i j)
    (hv : ∀ t ∈ Icc 0 p.T, a.v t i = a.v 0 i + ∫ u in Icc 0 t, dimAccel p a u i) :
    HasDerivAt (fun t => a.v t i) (dimAccel p a t0 i) t0 := by
  have hcont := dimAccel_continuousOn p hs a hf hx hd i
  have hIcc : Ioo 0 p.T ⊆ Icc 0 p.T := Ioo_subset_Icc_self
  have hint : ∀ t ∈ Icc 0 p.T, ∫ u in Icc 0 t, dimAccel p a u i
      = ∫ u in (0:ℝ)..t, dimAccel p a u i := by
    intro t ht
    rw [intervalIntegral.integral_of_le ht.1, integral_Icc_eq_integral_Ioc]
  have hII : IntervalIntegrable (fun u => dimAccel p a u i) volume 0 t0 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ht0.1.le]
    exact hcont.mono (Icc_subset_Icc le_rfl ht0.2.le)
  have hmeas := (hcont.mono hIcc).stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo t0 ht0
  have hC : ContinuousAt (fun u => dimAccel p a u i) t0 :=
    hcont.continuousAt (Icc_mem_nhds ht0.1 ht0.2)
  have hD : HasDerivAt (fun t => ∫ u in (0:ℝ)..t, dimAccel p a u i) (dimAccel p a t0 i) t0 :=
    intervalIntegral.integral_hasDerivAt_right hII hmeas hC
  have hev : (fun t => a.v t i) =ᶠ[nhds t0]
      fun t => a.v 0 i + ∫ u in (0:ℝ)..t, dimAccel p a u i := by
    filter_upwards [Ioo_mem_nhds ht0.1 ht0.2] with t ht
    rw [hv t (hIcc ht), hint t (hIcc ht)]
  have h2 := (hasDerivAt_const t0 (a.v 0 i)).add hD
  rw [zero_add] at h2
  exact h2.congr_of_eventuallyEq hev

theorem pair_second (p : StressParams) (hs : 0 < p.sigma) (F : StressPaths p.N)
    (I L : Fin p.N) (hIL : I ≠ L) (t0 : ℝ) (ht0 : t0 ∈ Ioo 0 p.T)
    (hf : ∀ t ∈ Icc 0 p.T, ∀ i, F.f t i = 0)
    (hx : ∀ i, ContinuousOn (fun t => F.x t i) (Icc 0 p.T))
    (hd : ∀ t ∈ Icc 0 p.T, ∀ i j, i ≠ j → 0 < relR F t i j)
    (hv : ∀ t ∈ Icc 0 p.T, ∀ i, F.v t i = F.v 0 i + ∫ u in Icc 0 t, dimAccel p F u i)
    (hW : ∀ t ∈ Icc 0 p.T, ∀ i, HasDerivWithinAt (fun u => F.x u i) (F.v t i) (Icc 0 p.T) t) :
    (∀ᶠ t in nhds t0, HasDerivAt (fun t => ‖F.x t I - F.x t L‖)
        (inner ℝ (F.x t I - F.x t L) (F.v t I - F.v t L) / ‖F.x t I - F.x t L‖) t) ∧
    ∃ K : ℝ, HasDerivAt (fun t => inner ℝ (F.x t I - F.x t L) (F.v t I - F.v t L) / ‖F.x t I - F.x t L‖) K t0 ∧
      p.lam * ∑ j, radT p.sigma (F.x t0 I - F.x t0 L) (F.x t0 I - F.x t0 j) ≤ K := by
  have hIcc : Ioo 0 p.T ⊆ Icc 0 p.T := Ioo_subset_Icc_self
  have hpos : 0 < relR F t0 I L := hd t0 (hIcc ht0) I L hIL
  have hX0 : F.x t0 I - F.x t0 L ≠ 0 := by
    intro h
    unfold relR relX at hpos
    rw [h, norm_zero] at hpos
    exact lt_irrefl _ hpos
  have hXd : ∀ᶠ t in nhds t0, HasDerivAt (fun t => F.x t I - F.x t L) (F.v t I - F.v t L) t := by
    filter_upwards [Ioo_mem_nhds ht0.1 ht0.2] with t ht
    exact ((hW t (hIcc ht) I).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).sub
      ((hW t (hIcc ht) L).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  have hVd : ∀ᶠ t in nhds t0, HasDerivAt (fun t => F.v t I - F.v t L)
      (dimAccel p F t I - dimAccel p F t L) t := by
    filter_upwards [Ioo_mem_nhds ht0.1 ht0.2] with t ht
    exact (vel_hasDerivAt p hs F I t ht (fun t ht i => hf t ht i) hx hd
        (fun t ht => hv t ht I)).sub
      (vel_hasDerivAt p hs F L t ht (fun t ht i => hf t ht i) hx hd (fun t ht => hv t ht L))
  obtain ⟨hall, K, hK, hKle⟩ := curve_second_ge hXd hVd hX0
  refine ⟨hall, K, hK, ?_⟩
  refine le_trans ?_ hKle
  apply le_of_eq
  have hw : ∀ j, (F.x t0 I - F.x t0 j) - (F.x t0 I - F.x t0 L) = F.x t0 L - F.x t0 j :=
    fun j => sub_sub_sub_cancel_left _ _ _
  rw [dimAccel_eq_sum p hs F t0 I (hf t0 (hIcc ht0) I),
    dimAccel_eq_sum p hs F t0 L (hf t0 (hIcc ht0) L)]
  unfold radT
  simp only [hw, inner_sub_right, real_inner_smul_right, inner_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

end Link

variable {n : ℕ}

theorem radial_sum_lower (s : ℝ) (hs : 0 < s) (hs1 : s < 1) {N : ℕ} (x : Fin N → E)
    (I L : Fin N) (hX : 0 < ‖x I - x L‖) (hX4 : ‖x I - x L‖ ≤ 1/4)
    (hd : ∀ j, I ≠ j → 0 < ‖x I - x j‖) :
    (1 - s) * (2:ℝ) ^ (-s) * ‖x I - x L‖ ^ (1 - s) *
        ((Finset.univ.filter (fun j => ‖x I - x j‖ ≤ ‖x I - x L‖)).card : ℝ)
      - 600000 * ‖x I - x L‖ * ∑ j ∈ Finset.univ.filter (fun j => I ≠ j),
          (1 + ‖x I - x j‖) ^ (-3:ℝ)
      ≤ ∑ j, radT s (x I - x L) (x I - x j) := by
  have hlow := Finset.sum_le_sum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
    radT_lower s hs hs1 (x I - x L) (x I - x j) hX hX4
  have eA : ∑ j, ((1 - s) * (2:ℝ) ^ (-s) * ‖x I - x L‖ ^ (1 - s) *
        (if ‖x I - x j‖ ≤ ‖x I - x L‖ then 1 else 0))
      = (1 - s) * (2:ℝ) ^ (-s) * ‖x I - x L‖ ^ (1 - s) *
        ((Finset.univ.filter (fun j => ‖x I - x j‖ ≤ ‖x I - x L‖)).card : ℝ) := by
    rw [← Finset.mul_sum, Finset.sum_boole]
  have eB : ∑ j, (600000 * ‖x I - x L‖ * (1 + ‖x I - x j‖) ^ (-3:ℝ) *
        (if x I - x j = 0 then 0 else 1))
      = 600000 * ‖x I - x L‖ * ∑ j ∈ Finset.univ.filter (fun j => I ≠ j),
          (1 + ‖x I - x j‖) ^ (-3:ℝ) := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : I = j
    · subst hij
      simp
    · have hz : x I - x j ≠ 0 := norm_pos_iff.1 (hd j hij)
      simp [hz, hij]
  rw [Finset.sum_sub_distrib, eA, eB] at hlow
  exact hlow

theorem radial_core (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (full : FullStress p a) (hfull : full.Valid p a) (H s τ : ℝ) (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T) (hτ : τ ∈ Ioo 0 (H*s)) (i l : Fin n) (hil : i ≠ l)
    (hr : scaledR a H τ i l ≤ 1/4) :
    deriv (deriv (fun u => scaledR a H u i l)) τ ≥
      (1 - p.sigma) * (2:ℝ) ^ (-p.sigma) * ell p H *
        ((Finset.univ.filter (fun j => j ≠ i ∧ scaledR a H τ i j ≤ scaledR a H τ i l)).card : ℝ) *
        (scaledR a H τ i l) ^ (1 - p.sigma) -
      600000 * ell p H * prefixFullM p a full H s τ i * scaledR a H τ i l := by
  obtain ⟨-, -, -, -, -, hσ, hσ1, hlam, -⟩ := ha.valid
  obtain ⟨jj, hHj, hH1, -⟩ := hH
  have hH0 : 0 < H := by linarith
  have hτ' : τ ∈ Icc 0 (H*s) := Ioo_subset_Icc_self hτ
  set t0 := τ / H with ht0def
  have hτH : H * t0 = τ := by rw [ht0def]; field_simp
  have hts : t0 < s := by
    rw [ht0def, div_lt_iff₀ hH0]; linarith [hτ.2, mul_comm H s]
  have ht0 : t0 ∈ Ioo 0 p.T := ⟨div_pos hτ.1 hH0, lt_of_lt_of_le hts hs.2⟩
  have ht0I : t0 ∈ Icc 0 p.T := Ioo_subset_Icc_self ht0
  have hxa : ∀ t ∈ Icc 0 p.T, ∀ k, a.x t k = full.paths.x t (full.embed k) :=
    fun t ht k => ((hfull.2 t ht).2.2 k).1
  have hfx : ∀ k, ContinuousOn (fun t => full.paths.x t k) (Icc 0 p.T) := fun k => (hfull.1 k).1
  have hdist : ∀ t ∈ Icc 0 p.T, ∀ k m, k ≠ m → 0 < relR full.paths t k m :=
    fun t ht => (hfull.2 t ht).1
  have hf : ∀ t ∈ Icc 0 p.T, ∀ k, full.paths.f t k = 0 :=
    fun t ht k => ((hfull.2 t ht).2.1 k).1
  have hW : ∀ t ∈ Icc 0 p.T, ∀ k,
      HasDerivWithinAt (fun u => full.paths.x u k) (full.paths.v t k) (Icc 0 p.T) t :=
    fun t ht k => ((hfull.2 t ht).2.1 k).2.1
  have hv : ∀ t ∈ Icc 0 p.T, ∀ k,
      full.paths.v t k = full.paths.v 0 k + ∫ u in Icc 0 t, dimAccel p full.paths u k :=
    fun t ht k => ((hfull.2 t ht).2.1 k).2.2
  have hIL : full.embed i ≠ full.embed l := fun h => hil (full.embed.injective h)
  obtain ⟨hρ, K, hK, hKle⟩ := pair_second p hσ full.paths (full.embed i) (full.embed l) hIL t0 ht0
    hf hfx hdist hv hW
  have hscale : deriv (deriv (fun u => ‖full.paths.x (u/H) (full.embed i)
      - full.paths.x (u/H) (full.embed l)‖)) τ = K / H^2 := by
    have := scale_second_deriv (ρ := fun t => ‖full.paths.x t (full.embed i)
        - full.paths.x t (full.embed l)‖)
      (ρ1 := fun t => inner ℝ (full.paths.x t (full.embed i) - full.paths.x t (full.embed l))
        (full.paths.v t (full.embed i) - full.paths.v t (full.embed l))
        / ‖full.paths.x t (full.embed i) - full.paths.x t (full.embed l)‖)
      (K := K) (H := H) (t0 := t0) hH0.ne' hρ hK
    rw [hτH] at this
    exact this
  have hev : (fun u => scaledR a H u i l) =ᶠ[nhds τ] (fun u => ‖full.paths.x (u/H) (full.embed i)
      - full.paths.x (u/H) (full.embed l)‖) := by
    have hT' : Filter.Tendsto (fun u : ℝ => u / H) (nhds τ) (nhds t0) :=
      (continuous_id.div_const H).tendsto τ
    filter_upwards [hT'.eventually (Ioo_mem_nhds ht0.1 ht0.2)] with u hu
    have hu' : u / H ∈ Icc 0 p.T := Ioo_subset_Icc_self hu
    simp only [scaledR, relR, relX]
    rw [hxa _ hu' i, hxa _ hu' l]
  have hd2 : deriv (deriv (fun u => scaledR a H u i l)) τ
      = deriv (deriv (fun u => ‖full.paths.x (u/H) (full.embed i)
      - full.paths.x (u/H) (full.embed l)‖)) τ := (hev.deriv).deriv_eq
  have hXr : scaledR a H τ i l = ‖full.paths.x t0 (full.embed i)
      - full.paths.x t0 (full.embed l)‖ := by
    simp only [scaledR, relR, relX]
    rw [hxa _ ht0I i, hxa _ ht0I l]
  have hX0pos : 0 < ‖full.paths.x t0 (full.embed i) - full.paths.x t0 (full.embed l)‖ :=
    hdist t0 ht0I _ _ hIL
  have hX14 : ‖full.paths.x t0 (full.embed i) - full.paths.x t0 (full.embed l)‖ ≤ 1/4 := by
    rw [← hXr]; exact hr
  have hS := radial_sum_lower p.sigma hσ hσ1 (fun k => full.paths.x t0 k) (full.embed i)
    (full.embed l) hX0pos hX14 (fun j hj => hdist t0 ht0I _ _ hj)
  beta_reduce at hS
  rw [← hXr] at hS
  have e1 : ∀ j, scaledR a H τ i j = ‖full.paths.x t0 (full.embed i)
      - full.paths.x t0 (full.embed j)‖ := fun j => by
    simp only [scaledR, relR, relX]
    rw [hxa _ ht0I i, hxa _ ht0I j]
  have hcard : (Finset.univ.filter (fun j => j ≠ i ∧ scaledR a H τ i j ≤ scaledR a H τ i l)).card
      ≤ (Finset.univ.filter (fun j : Fin p.N => ‖full.paths.x t0 (full.embed i)
          - full.paths.x t0 j‖ ≤ scaledR a H τ i l)).card := by
    apply Finset.card_le_card_of_injOn full.embed
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rw [← e1 j]
      exact hj.2
    · intro j1 _ j2 _ h
      exact full.embed.injective h
  have hN : ((Finset.univ.filter (fun j => j ≠ i ∧ scaledR a H τ i j ≤ scaledR a H τ i l)).card : ℝ)
      ≤ ((Finset.univ.filter (fun j : Fin p.N => ‖full.paths.x t0 (full.embed i)
          - full.paths.x t0 j‖ ≤ scaledR a H τ i l)).card : ℝ) := by
    exact_mod_cast hcard
  have hLC : prefixFullM p a full H s τ i = ∑ j ∈ Finset.univ.filter (fun j => full.embed i ≠ j),
      (1 + ‖full.paths.x t0 (full.embed i) - full.paths.x t0 j‖) ^ (-3:ℝ) := by
    simp only [prefixFullM, localCountM, scaledR, relR, relX, if_pos hτ']
    rfl
  have hcpos : 0 ≤ (1 - p.sigma) * (2:ℝ) ^ (-p.sigma) * scaledR a H τ i l ^ (1 - p.sigma) :=
    mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (by norm_num) _))
      (Real.rpow_nonneg (by rw [hXr]; exact norm_nonneg _) _)
  have hmono := mul_le_mul_of_nonneg_left hN hcpos
  have hSlow : (1 - p.sigma) * (2:ℝ) ^ (-p.sigma) * scaledR a H τ i l ^ (1 - p.sigma) *
      ((Finset.univ.filter (fun j => j ≠ i ∧ scaledR a H τ i j ≤ scaledR a H τ i l)).card : ℝ)
      - 600000 * scaledR a H τ i l * ∑ j ∈ Finset.univ.filter (fun j => full.embed i ≠ j),
          (1 + ‖full.paths.x t0 (full.embed i) - full.paths.x t0 j‖) ^ (-3:ℝ)
      ≤ ∑ j, radT p.sigma (full.paths.x t0 (full.embed i) - full.paths.x t0 (full.embed l))
          (full.paths.x t0 (full.embed i) - full.paths.x t0 j) := by
    linarith [hmono, hS]
  have hpos : 0 ≤ ell p H := by
    unfold ell
    exact div_nonneg hlam.le (sq_nonneg _)
  have hfinal := mul_le_mul_of_nonneg_left hSlow hpos
  have hchain : ell p H * ∑ j, radT p.sigma (full.paths.x t0 (full.embed i)
      - full.paths.x t0 (full.embed l)) (full.paths.x t0 (full.embed i) - full.paths.x t0 j)
      ≤ K / H^2 := by
    unfold ell
    rw [div_mul_eq_mul_div]
    gcongr
  have expand : (1 - p.sigma) * (2:ℝ) ^ (-p.sigma) * ell p H *
      ((Finset.univ.filter (fun j => j ≠ i ∧ scaledR a H τ i j ≤ scaledR a H τ i l)).card : ℝ) *
      (scaledR a H τ i l) ^ (1 - p.sigma) -
      600000 * ell p H * (∑ j ∈ Finset.univ.filter (fun j => full.embed i ≠ j),
          (1 + ‖full.paths.x t0 (full.embed i) - full.paths.x t0 j‖) ^ (-3:ℝ)) *
        scaledR a H τ i l
      = ell p H * ((1 - p.sigma) * (2:ℝ) ^ (-p.sigma) * scaledR a H τ i l ^ (1 - p.sigma) *
      ((Finset.univ.filter (fun j => j ≠ i ∧ scaledR a H τ i j ≤ scaledR a H τ i l)).card : ℝ)
      - 600000 * scaledR a H τ i l * ∑ j ∈ Finset.univ.filter (fun j => full.embed i ≠ j),
          (1 + ‖full.paths.x t0 (full.embed i) - full.paths.x t0 j‖) ^ (-3:ℝ)) := by
    ring
  rw [hd2, hscale, hLC, ge_iff_le, expand]
  linarith [hfinal, hchain]

end RepulsiveChaos
