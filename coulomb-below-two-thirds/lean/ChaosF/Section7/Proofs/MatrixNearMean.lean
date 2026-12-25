module
public import ChaosF.Section4.Proofs.PrcCellB
public import ChaosF.Section4.Proofs.PrcProb
public import ChaosF.Section4.Proofs.PrcMeas
public import ChaosF.Section4.Proofs.PrcScaleFacts
public import ChaosF.Section4.Proofs.SquareNearPrice

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical Finset
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Near price on two slow marks. On the frozen price list this is
exactly bn away from the diagonal. -/
noncomputable def matrixNearPrice {N : ℕ} (I : Step N) (E : Env) (back : Bool) (z w : Phase) : ℝ :=
  if ‖z.2‖≤logScale N^2 ∧ ‖w.2‖≤logScale N^2 ∧ I.pr E back z w≤dPlus I.h N
  then I.pb E back z w else 0

theorem matrix_near_price_meas {N : ℕ} (I : Step N) (E : Env) (back : Bool)
    {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (hI : I.InTime E.T) :
    Measurable (Function.uncurry (matrixNearPrice I E back)) := by
  apply Measurable.ite ((measurableSet_le measurable_fst.snd.norm measurable_const).inter
    ((measurableSet_le measurable_snd.snd.norm measurable_const).inter
      (measurableSet_le (prc_pr_measurable hE I hI back) measurable_const)))
  · unfold Step.pb
    exact measurable_const.div ((prc_pr_measurable hE I hI back).mul (prc_pu_measurable hE I hI back))
  · exact measurable_const

theorem matrix_near_price_nonneg {N : ℕ} (I : Step N) (E : Env) (back : Bool)
    (hh : 0<I.h) (hab : I.a≤I.b) (z w : Phase) : 0≤matrixNearPrice I E back z w := by
  unfold matrixNearPrice Step.pb
  split_ifs
  · have hr : 0≤I.pr E back z w := (Real.rpow_nonneg (Nat.cast_nonneg N) _).trans (prc_cell_pr_ge_eps I E back z w hab)
    have hu : 0≤I.pu E back z w := (norm_nonneg _).trans (le_max_left _ _)
    exact div_nonneg (by unfold charge; positivity) (mul_nonneg hr hu)
  · exact le_rfl

set_option maxHeartbeats 750000 in
/-- Conditional truncated near-price mean. Use the actual step prices
and the already checked dyadic cell catalogue. Its per-cell mean is
O(q h dPlus L^6); the catalogue costs only L². -/
theorem matrix_near_price_mean (T pad Cf cf : ℝ) :
    ∃ C : ℝ,0<C ∧ ∃ m N₀ : ℕ,∀ (E : Env) (N : ℕ),N₀≤N→2≤N→E.Good pad Cf cf→E.T=T→
      ∀ I : Step N,I.Scales→I.InTime T→∀ (back : Bool) (z : Phase),
      ∫⁻ w,ENNReal.ofReal (matrixNearPrice I E back z w) ∂RepulsiveChaos.markLaw E.f (I.from' back)≤
        ENNReal.ofReal (C*logScale N^m*(charge N*I.h*dPlus I.h N)) := by
  obtain ⟨C,hC,m,N₁,hprob⟩ := prc_pair_prob_proof T pad Cf cf
  obtain ⟨N₂,h₂⟩ := prc_L_sq_sch1_small
  refine ⟨32768*C,by positivity,m+8,N₁+N₂+2,?_⟩
  intro E N hN hN₂ hE hET I hI htime back z
  subst T
  have hβ : E.β≤1 := by linarith [hE.beta.2]
  have hs : PrcCellScales E I := prc_cell_scales_of hN₂ (h₂ N (by omega)) hβ hI htime.order
  have hh := hs.h_pos
  have hL : 1≤logScale N := prc_logScale_ge_one hN₂
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hε : 0<E.ε N := Real.rpow_pos_of_pos hn _
  have hdp : 0<dPlus I.h N := Real.rpow_pos_of_pos (mul_pos hn hh) _
  have hdh := square_dPlus_le_h I hN₂ hI
  have hq : 0≤charge N := by unfold charge; positivity
  let μ := RepulsiveChaos.markLaw E.f (I.from' back)
  let r := fun w=>I.pr E back z w
  let u := fun w=>I.pu E back z w
  let Good := fun w : Phase=>‖z.2‖≤logScale N^2 ∧ ‖w.2‖≤logScale N^2 ∧ r w≤dPlus I.h N
  let cell := fun w=>(prcIdx (E.ε N) (r w),prcIdx (E.ε N/I.h) (u w))
  let Grid := range (prcGrid N) ×ˢ range (prcGrid N)
  have hfact (w : Phase) (hw : Good w) :
      E.ε N≤r w ∧ r w/I.h≤u w ∧ u w≤2*logScale N^2 :=
    prc_cell_pair_facts hs z w hw.1 hw.2.1 (hw.2.2.trans hdh)
  have hcell (w : Phase) (hw : Good w) : cell w∈Grid := by
    obtain ⟨h1,h2⟩ := prc_cell_idx hs (hfact w hw).1 (hw.2.2.trans hdh) (hfact w hw).2.1 (hfact w hw).2.2
    exact mem_product.mpr ⟨mem_range.mpr h1,mem_range.mpr h2⟩
  let rep := fun c : ℕ×ℕ=>if h : ∃ w,Good w ∧ cell w=c then Classical.choose h else z
  have hrep (c : ℕ×ℕ) (hc : ∃ w,Good w ∧ cell w=c) :
      Good (rep c) ∧ cell (rep c)=c := by
    unfold rep
    rw [dif_pos hc]
    exact Classical.choose_spec hc
  let U := fun c=>min (2*u (rep c)) (2*logScale N^2)
  let R := fun c=>min (2*r (rep c)) (I.h*U c)
  let A := fun c=>{w : Phase | ‖w.2‖≤logScale N^2 ∧ r w≤R c ∧ u w≤U c}
  let B := fun c=>4*charge N/(r (rep c)*u (rep c))
  let g := fun c w=>if (∃ w',Good w' ∧ cell w'=c) then (A c).indicator (fun _=>ENNReal.ofReal (B c)) w else 0
  have hAm (c : ℕ×ℕ) : MeasurableSet (A c) := by
    exact (measurableSet_le continuous_snd.norm.measurable measurable_const).inter
      ((measurableSet_le ((prc_pr_measurable hE I htime back).comp (measurable_const.prodMk measurable_id)) measurable_const).inter
        (measurableSet_le ((prc_pu_measurable hE I htime back).comp (measurable_const.prodMk measurable_id)) measurable_const))
  have hgm (c : ℕ×ℕ) : Measurable (g c) := by
    unfold g
    split_ifs
    · exact measurable_const.indicator (hAm c)
    · exact measurable_const
  have hmain (w : Phase) : ENNReal.ofReal (matrixNearPrice I E back z w)≤∑ c∈Grid,g c w := by
    by_cases hw : Good w
    swap
    · simp [matrixNearPrice,show ¬(‖z.2‖≤logScale N^2 ∧ ‖w.2‖≤logScale N^2 ∧ I.pr E back z w≤dPlus I.h N) from hw]
    let c := cell w
    have hc : c∈Grid := hcell w hw
    have he : ∃ w',Good w' ∧ cell w'=c := ⟨w,hw,rfl⟩
    obtain ⟨hr₀,hu₀,hu₁⟩ := hfact (rep c) (hrep c he).1
    obtain ⟨hr₁,hu₁',hu₂⟩ := hfact w hw
    have hru₀ : 0<r (rep c) := hε.trans_le hr₀
    have hru₁ : 0<r w := hε.trans_le hr₁
    have huu₀ : 0<u (rep c) := (div_pos hru₀ hh).trans_le hu₀
    have huu₁ : 0<u w := (div_pos hru₁ hh).trans_le hu₁'
    have hec : cell w=cell (rep c) := (hrep c he).2.symm
    have er := congrArg Prod.fst hec
    have eu := congrArg Prod.snd hec
    obtain ⟨hrr,hrr'⟩ := prc_cell_bounds hε hr₁ hr₀ er
    obtain ⟨huu,huu'⟩ := prc_cell_bounds (div_pos hε hh)
      ((div_le_div_of_nonneg_right hr₁ hh.le).trans hu₁') ((div_le_div_of_nonneg_right hr₀ hh.le).trans hu₀) eu
    have hU : u w≤U c := le_min huu hu₂
    have hR : r w≤R c := le_min hrr ((div_le_iff₀ hh).mp (hu₁'.trans hU) |>.trans_eq (mul_comm _ _))
    have haw : w∈A c := ⟨hw.2.1,hR,hU⟩
    have hg : g c w=ENNReal.ofReal (B c) := by unfold g; rw [ite_eq_left he,indicator_of_mem haw]
    refine (show ENNReal.ofReal (matrixNearPrice I E back z w)≤g c w from ?_).trans (single_le_sum (f:=fun c=>g c w) (fun _ _=>zero_le) hc)
    rw [hg,show matrixNearPrice I E back z w=I.pb E back z w from if_pos hw]
    apply ENNReal.ofReal_le_ofReal
    unfold Step.pb B
    apply (div_le_iff₀ (mul_pos hru₁ huu₁)).mpr
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (mul_pos hru₀ huu₀)).mpr
    have H := mul_le_mul hrr' huu' (by positivity) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left H hq]
  have hmean (c : ℕ×ℕ) :
      ∫⁻ w,g c w ∂μ≤ENNReal.ofReal (2048*C*logScale N^(m+6)*(charge N*I.h*dPlus I.h N)) := by
    by_cases he : ∃ w,Good w ∧ cell w=c
    swap
    · simp only [g,ite_eq_right he,lintegral_zero,zero_le]
    obtain ⟨hr₀,hu₀,hu₁⟩ := hfact (rep c) (hrep c he).1
    have hrr : r (rep c)≤dPlus I.h N := (hrep c he).1.2.2
    have hru₀ : 0<r (rep c) := hε.trans_le hr₀
    have huu₀ : 0<u (rep c) := (div_pos hru₀ hh).trans_le hu₀
    obtain ⟨hRε,hRhalf,hRU,hU2⟩ := prc_cell_RU hs hr₀ (hrr.trans hdh) hu₀ (show U c=_ from rfl) (show R c=_ from rfl)
    have hR0 : 0≤R c := hε.le.trans hRε
    have hU0 : 0≤U c := (div_nonneg hR0 hh.le).trans hRU
    have hprob' := hprob E hE rfl N (by omega) hN₂ I hI htime back z (hrep c he).1.1 (R c) (U c)
      hRε (hRhalf.trans (by norm_num)) hRU (hU2.trans (by nlinarith [sq_nonneg (logScale N)] : 2*logScale N^2≤4*logScale N^2))
    have hB : 0≤B c := div_nonneg (by positivity) (mul_nonneg hru₀.le huu₀.le)
    simp only [g,he,ite_true,lintegral_indicator_const (hAm c)]
    refine (mul_le_mul_right hprob' _).trans ?_
    rw [←ENNReal.ofReal_mul hB]
    apply ENNReal.ofReal_le_ofReal
    have hR2 : R c≤2*r (rep c) := min_le_left _ _
    have hU2' : U c≤2*u (rep c) := min_le_left _ _
    have hx : I.h*R c^2*U c^4≤64*(I.h*r (rep c)^2*u (rep c)^4) := by
      have h1 := pow_le_pow_left₀ hR0 hR2 2
      have h2 := pow_le_pow_left₀ hU0 hU2' 4
      have := mul_le_mul (mul_le_mul_of_nonneg_left h1 hh.le) h2 (by positivity) (by positivity)
      nlinarith
    calc
      _ ≤ B c*(C*logScale N^m*(64*(I.h*r (rep c)^2*u (rep c)^4))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (by positivity)) hB
      _ = 256*C*logScale N^m*(charge N*I.h*r (rep c)*u (rep c)^3) := by unfold B; field_simp; ring
      _ ≤ 256*C*logScale N^m*(charge N*I.h*dPlus I.h N*(2*logScale N^2)^3) := by gcongr
      _ = _ := by rw [pow_add]; ring
  calc
    _ ≤ ∫⁻ w,∑ c∈Grid,g c w ∂μ := lintegral_mono hmain
    _ = ∑ c∈Grid,∫⁻ w,g c w ∂μ := lintegral_finsetSum _ (fun c _=>hgm c)
    _ ≤ ∑ _c∈Grid,ENNReal.ofReal (2048*C*logScale N^(m+6)*(charge N*I.h*dPlus I.h N)) :=
      Finset.sum_le_sum fun c _=>hmean c
    _ ≤ _ := by
      rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _=>by positivity : ∀ a∈Grid,0≤2048*C*logScale N^(m+6)*(charge N*I.h*dPlus I.h N)),
        Finset.sum_const,nsmul_eq_mul]
      apply ENNReal.ofReal_le_ofReal
      have hG : (Grid.card:ℝ)≤16*logScale N^2 := by
        unfold Grid
        rw [prc_grid_card,Nat.cast_mul]
        have := prc_grid_le hL
        nlinarith
      have H := mul_le_mul_of_nonneg_right hG (show 0≤2048*C*logScale N^(m+6)*(charge N*I.h*dPlus I.h N) by positivity)
      refine H.trans_eq ?_
      simp only [pow_add]
      ring

end ChaosF.Proofs
