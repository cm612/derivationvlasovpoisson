module

public import RieszChaos.ProofsB.VarSup.PicardAffine
public import RieszChaos.ProofsB.VarSup.PicardLinear
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Normed.Group.Bounded

/-! # Open parameter boxes with a margin

Adapted from the InfoData estimates for PerturbReserveBox, PerturbParameterSaturation, PerturbSaturationEmbed, PerturbTopJet.
-/

@[expose] public section
namespace RieszChaos.ProofsB.VarSupPicard

section
open Set MeasureTheory Finset Metric
open scoped ContDiff

theorem perturb_input_scaled {M m ell : ℕ} {a : ℝ} {C : ℕ→ℝ}
    {B : Phase→ℝ} {h : Fin ell→Phase→ℝ}
    (H : PerturbInput M m ell a C B h) (c : ℝ) (hc : 1≤c) :
    PerturbInput M m ell a (fun r=>c*C r) B (fun i z=>c*h i z) := by
  refine ⟨H.M_ge,H.m_ge,H.a_pos,H.a_small,fun r=>mul_nonneg (by linarith) (H.const_nonneg r),
    H.background_reg,fun i=>contDiff_const.mul (H.bump_reg i),?_,?_⟩
  · intro r hr z
    exact (H.background_bound r hr z).trans (le_mul_of_one_le_left (H.const_nonneg r) hc)
  · intro r hr z
    have hh (i : Fin ell) : ContDiff ℝ (r : ℕ∞) (h i) := (H.bump_reg i).of_le (by exact_mod_cast hr)
    calc
      _ = ∑ i,c*‖iteratedFDeriv ℝ r (h i) z‖ := by
        apply Finset.sum_congr rfl
        intro i _
        change ‖iteratedFDeriv ℝ r (fun w=>c • h i w) z‖=_
        rw [iteratedFDeriv_const_smul_apply' (hh i).contDiffAt,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤c)]
      _ = c*(∑ i,‖iteratedFDeriv ℝ r (h i) z‖) := by rw [Finset.mul_sum]
      _ ≤ c*(C r*(m:ℝ)^(3+r)) := mul_le_mul_of_nonneg_left (H.bumps_bound r hr z) (by linarith)
      _ = _ := by ring

theorem perturb_datum_scaled {ell : ℕ} (L : ℝ) (B : Phase→ℝ) (h : Fin ell→Phase→ℝ)
    (c : ℝ) (hc : c≠0) (η : ParameterSpace ell) :
    PerturbDatum L B (fun i z=>c*h i z) (c⁻¹ • η)=PerturbDatum L B h η := by
  have he : PerturbWeight L B (fun i z=>c*h i z) (c⁻¹ • η)=PerturbWeight L B h η := by
    funext z
    unfold PerturbWeight
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    change c⁻¹*η i*(c*h i z)=_
    field_simp
  unfold PerturbDatum
  rw [he]

def ReserveBox (a : ℝ) (ell j : ℕ) : Set (ParameterSpace ell) :=
  {η | ∀ i,|η i|<(6-(j:ℝ))*a}

theorem reserve_open (a : ℝ) (ell j : ℕ) : IsOpen (ReserveBox a ell j) := by
  have he : ReserveBox a ell j=⋂ i : Fin ell,{η : ParameterSpace ell | |η i|<(6-(j:ℝ))*a} := by
    ext η; simp [ReserveBox]
  rw [he]
  exact isOpen_iInter_of_finite fun i=>isOpen_lt
    (continuous_abs.comp (EuclideanSpace.proj (𝕜:=ℝ) i).continuous) continuous_const

theorem reserve_antitone {a : ℝ} (ha : 0<a) (ell : ℕ) : Antitone (ReserveBox a ell) := by
  intro i j hij η hη k
  exact (hη k).trans_le (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (by exact_mod_cast hij) _) ha.le)

theorem reserve_convex (a : ℝ) (ell j : ℕ) : Convex ℝ (ReserveBox a ell j) := by
  intro x hx y hy b c hb hc hbc i
  have h1 := hx i
  have h2 := hy i
  have hR : b*(6-(j:ℝ))*a+c*(6-(j:ℝ))*a=(6-(j:ℝ))*a := by
    linear_combination (a*(6-(j:ℝ)))*hbc
  change |b*x i+c*y i|<(6-(j:ℝ))*a
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul,abs_of_nonneg hb,abs_mul,abs_of_nonneg hc]
  rcases eq_or_lt_of_le hb with hbe|hbp
  · have hc1 : c=1 := by linarith
    simpa [hbe.symm,hc1] using h2
  · have h := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1 hbp) (mul_le_mul_of_nonneg_left h2.le hc)
    exact h.trans_eq (by linear_combination (6-(j:ℝ))*a*hbc)

theorem reserve_buffer {a : ℝ} (_ha : 0<a) (ell j : ℕ) (x : ParameterSpace ell)
    (hx : x∈ReserveBox a ell (j+1)) : closedBall x a⊆ReserveBox a ell j := by
  intro y hy i
  have hd : |y i-x i|≤a := by
    have h := PiLp.norm_apply_le (p:=2) (y-x) i
    have hn : ‖y-x‖≤a := by simpa [Metric.mem_closedBall,dist_eq_norm] using hy
    exact (by simpa only [PiLp.sub_apply,Real.norm_eq_abs] using h : |y i-x i|≤‖y-x‖).trans hn
  have h := hx i
  have he : y i=(y i-x i)+x i := by ring
  rw [he]
  exact (abs_add_le _ _).trans_lt (by push_cast at h; linarith)

theorem doubled_subset_reserve {a : ℝ} (ha : 0<a) (ell : ℕ) :
    doubledParameterBox a ell⊆ReserveBox a ell 3 := by
  intro η hη i
  exact (hη i).trans_lt (by norm_num; linarith)

end

section
open Set Metric Filter Finset
open scoped ContDiff Topology

theorem parameter_saturation (ell k : ℕ) (s : Set (ParameterSpace ell))
    (hs : IsOpen s) (hcv : Convex ℝ s) (p : ParameterSpace ell) (hp : p∈s) :
    ∃ σ : ParameterSpace ell→ParameterSpace ell,
      (∀ q,σ q∈s) ∧ ContDiff ℝ k σ ∧
      (σ =ᶠ[𝓝 p] id) ∧
      ∃ R : ℝ,∀ j≤k,1≤j→∀ q,‖iteratedFDeriv ℝ j σ q‖≤R := by
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hp)
  let χ : ContDiffBump p := ⟨r/4,r/2,by positivity,by linarith⟩
  have hsupport : tsupport (χ : ParameterSpace ell→ℝ)⊆s := by
    rw [χ.tsupport_eq]
    exact (closedBall_subset_ball (by dsimp [χ]; linarith)).trans hball
  let q : ParameterSpace ell→ParameterSpace ell := fun x=>χ x • (x-p)
  let σ := fun x=>p+q x
  have hχ : ContDiff ℝ k (χ : ParameterSpace ell→ℝ) := χ.contDiff
  have hqc : ContDiff ℝ k q := hχ.smul (contDiff_id.sub contDiff_const)
  have hσc : ContDiff ℝ k σ := contDiff_const.add hqc
  have hqcomp : HasCompactSupport q := χ.hasCompactSupport.smul_right
  refine ⟨σ,?_,hσc,?_,?_⟩
  · intro x
    by_cases hx : χ x=0
    · simpa [σ,q,hx] using hp
    have hx' : x∈s := hsupport (subset_tsupport _ (show x∈Function.support (χ : ParameterSpace ell→ℝ) from hx))
    have hc0 : 0≤χ x := χ.nonneg
    have hc1 : χ x≤1 := χ.le_one
    have H := hcv hp hx' (sub_nonneg.mpr hc1) hc0 (by ring : (1-χ x)+χ x=1)
    have he : σ x=(1-χ x) • p+χ x • x := by unfold σ q; module
    rwa [he]
  · have hnear : closedBall p χ.rIn∈𝓝 p := closedBall_mem_nhds p χ.rIn_pos
    filter_upwards [hnear] with x hx
    have hc := χ.one_of_mem_closedBall hx
    simp [σ,q,hc]
  · have H (j : ℕ) (hj : j≤k) : ∃ R : ℝ,0≤R ∧ ∀ x,‖iteratedFDeriv ℝ j q x‖≤R := by
      have hcc : Continuous (iteratedFDeriv ℝ j q) := hqc.continuous_iteratedFDeriv (by exact_mod_cast hj)
      have hcpt := hqcomp.iteratedFDeriv (𝕜:=ℝ) j
      obtain ⟨R,hR⟩ := hcpt.isCompact.exists_bound_of_continuousOn hcc.continuousOn
      refine ⟨max R 0,le_max_right _ _,fun x=>?_⟩
      by_cases hx : x∈tsupport (iteratedFDeriv ℝ j q)
      · exact (hR x hx).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hx,norm_zero]
        exact le_max_right _ _
    choose R hR hRbd using H
    let D := ∑ j∈Finset.range (k+1),max (if hj : j≤k then R j hj else 0) 0
    refine ⟨D,?_⟩
    intro j hj h1 x
    unfold σ
    rw [show (fun x=>p+q x)=(fun x=>q x+p) by funext x; exact add_comm _ _,iteratedFDeriv_add_const_apply h1 p]
    exact (hRbd j hj x).trans (by
      have H := Finset.single_le_sum (f:=fun j=>max (if hj : j≤k then R j hj else 0) 0)
        (fun j _=>le_max_right _ _) (Finset.mem_range.mpr (by omega : j<k+1))
      simp only [dite_eq_left hj] at H
      exact (le_max_left _ _).trans H)

end

section
open Set
open scoped ContDiff

theorem multilinear_prod_bound {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {j : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin j=>E) F)
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin j=>E) G) :
    ‖A.prod B‖≤max ‖A‖ ‖B‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (le_trans (norm_nonneg _) (le_max_left _ _))
  intro v
  change max ‖A v‖ ‖B v‖≤max ‖A‖ ‖B‖*∏ i,‖v i‖
  exact max_le ((A.le_opNorm v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    ((B.le_opNorm v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

theorem saturation_embed_jets (ell k : ℕ) (σ : ParameterSpace ell→ParameterSpace ell)
    (hc : ContDiff ℝ k σ) (hσ : ∃ R : ℝ,∀ j≤k,1≤j→∀ p,‖iteratedFDeriv ℝ j σ p‖≤R) :
    let L := fun p : ParameterSpace ell×Phase=>(σ p.1,position p.2)
    ContDiff ℝ k L ∧ ∃ R : ℝ,∀ j≤k,1≤j→∀ p,‖iteratedFDeriv ℝ j L p‖≤R := by
  dsimp only
  obtain ⟨R,hR⟩ := hσ
  let V := ParameterSpace ell×Phase
  let A := ContinuousLinearMap.fst ℝ (ParameterSpace ell) Phase
  let B := (ContinuousLinearMap.fst ℝ Pos Pos).comp (ContinuousLinearMap.snd ℝ (ParameterSpace ell) Phase)
  have hA : ‖A‖≤1 := ContinuousLinearMap.norm_fst_le _ _ _
  have hB : ‖B‖≤1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_fst_le _ _ _) (norm_nonneg _)).trans (by rw [one_mul]; exact ContinuousLinearMap.norm_snd_le _ _ _))
  have hAc : ContDiff ℝ k (σ ∘ A) := hc.comp A.contDiff
  have hBc : ContDiff ℝ k B := B.contDiff
  refine ⟨hAc.prodMk hBc, max R 1,?_⟩
  intro j hj hj1 p
  have hEq : (fun p : V=>(σ p.1,position p.2))=fun p=>(σ (A p),B p) := rfl
  rw [hEq]
  change ‖iteratedFDeriv ℝ j (fun x => ((σ ∘ A) x,B x)) p‖≤_
  rw [iteratedFDeriv_prodMk (hAc.contDiffAt) hBc.contDiffAt (by exact_mod_cast hj)]
  refine (multilinear_prod_bound _ _).trans (max_le ?_ ?_)
  · change ‖iteratedFDeriv ℝ j (σ ∘ A) p‖≤_
    rw [A.iteratedFDeriv_comp_right hc p (by exact_mod_cast hj)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hA)).trans
      ((hR j hj hj1 _).trans (le_max_left _ _))
  · exact (linear_positive_jet B j hj1 p).trans (hB.trans (le_max_right _ _))

end

section
open Set Finset
open scoped ContDiff

theorem partition_partSize_lt {n : ℕ} (p : OrderedFinpartition n)
    (h : 2≤p.length) (i : Fin p.length) : p.partSize i<n := by
  classical
  have hsum : ∑ a : Fin p.length,p.partSize a=n := by
    simpa using p.sum_sigma_eq_sum (fun _ : Fin n=>(1:ℕ))
  have hex : ∃ j : Fin p.length,j≠i := by
    let a : Fin p.length := ⟨0,by omega⟩
    let b : Fin p.length := ⟨1,by omega⟩
    by_cases ha : a=i
    · exact ⟨b,fun hb=>by have hg := congrArg Fin.val (ha.trans hb.symm); simp [a,b] at hg⟩
    · exact ⟨a,ha⟩
  obtain ⟨j,hj⟩ := hex
  have hle : p.partSize j≤∑ k ∈ (Finset.univ.erase i),p.partSize k :=
    single_le_sum (fun k _=>Nat.zero_le _) (mem_erase.mpr ⟨hj,mem_univ _⟩)
  have he := sum_erase_add (s:=Finset.univ) (f:=p.partSize) (mem_univ i)
  rw [hsum] at he
  have hp := p.partSize_pos j
  omega

theorem comp_linear_top {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n : ℕ} (hn : 2≤n) {f : E→F} {g : F→G} (x : E)
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g (f x)) {D : ℝ} (hD : 1≤D)
    (hfb : ∀ j : ℕ,1≤j→j<n→‖iteratedFDeriv ℝ j f x‖≤D)
    (hgb : ∀ j : ℕ,1≤j→j<n→‖iteratedFDeriv ℝ j g (f x)‖≤D) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖≤
      (Fintype.card (OrderedFinpartition n):ℝ)*D^(n+1)*
        (1+‖iteratedFDeriv ℝ n f x‖+‖iteratedFDeriv ℝ n g (f x)‖) := by
  classical
  let X := ‖iteratedFDeriv ℝ n f x‖
  let Y := ‖iteratedFDeriv ℝ n g (f x)‖
  have hX : 0≤X := norm_nonneg _
  have hY : 0≤Y := norm_nonneg _
  rw [iteratedFDeriv_comp hg hf le_rfl]
  unfold FormalMultilinearSeries.taylorComp
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ p : OrderedFinpartition n,D^(n+1)*(1+X+Y) := by
      apply sum_le_sum
      intro p _
      have hp1 := p.length_pos (by omega : 0<n)
      have hp2 := p.length_le
      have hnorm := p.norm_compAlongOrderedFinpartition_le ((ftaylorSeries ℝ g (f x)) p.length)
        (fun i=>(ftaylorSeries ℝ f x) (p.partSize i))
      refine hnorm.trans ?_
      simp only [ftaylorSeries]
      by_cases h : p.length=1
      · have hprod : (∏ i : Fin p.length,‖iteratedFDeriv ℝ (p.partSize i) f x‖)≤D+X := by
          calc
            _ ≤ ∏ _i : Fin p.length,(D+X) := prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun i _=>by
              rcases lt_or_eq_of_le (p.partSize_le i) with hlt|he
              · exact (hfb _ (p.partSize_pos i) hlt).trans (le_add_of_nonneg_right hX)
              · rw [he]; exact le_add_of_nonneg_left (by linarith))
            _ = _ := by simp [h]
        have ho := hgb p.length (by omega) (by omega)
        calc
          _ ≤ D*(D+X) := mul_le_mul ho hprod (prod_nonneg fun _ _=>norm_nonneg _) (by linarith)
          _ ≤ D^(n+1)*(1+X+Y) := by
            have hd2 : D^2≤D^(n+1) := pow_le_pow_right₀ hD (by omega)
            have hd1 : D≤D^(n+1) := by simpa using pow_le_pow_right₀ hD (show 1≤n+1 by omega)
            nlinarith [mul_le_mul_of_nonneg_right hd1 hX,mul_nonneg (pow_nonneg (by linarith : 0≤D) (n+1)) hY]
      · have hp : 2≤p.length := by omega
        have hprod : (∏ i : Fin p.length,‖iteratedFDeriv ℝ (p.partSize i) f x‖)≤D^n := by
          calc
            _ ≤ ∏ _i : Fin p.length,D := prod_le_prod₀ (fun _ _=>norm_nonneg _)
              (fun i _=>hfb _ (p.partSize_pos i) (partition_partSize_lt p hp i))
            _ = D^p.length := by simp
            _ ≤ _ := pow_le_pow_right₀ hD hp2
        have ho : ‖iteratedFDeriv ℝ p.length g (f x)‖≤D+Y := by
          rcases lt_or_eq_of_le hp2 with hlt|he
          · exact (hgb _ hp1 hlt).trans (le_add_of_nonneg_right hY)
          · rw [he]; exact le_add_of_nonneg_left (by linarith)
        calc
          _ ≤ (D+Y)*D^n := mul_le_mul ho hprod (prod_nonneg fun _ _=>norm_nonneg _) (by linarith)
          _ ≤ D^(n+1)*(1+X+Y) := by
            rw [pow_succ D n]
            have hd := mul_le_mul_of_nonneg_left hD (pow_nonneg (by linarith : 0≤D) n)
            nlinarith [mul_le_mul_of_nonneg_right hd hY,mul_nonneg (mul_nonneg (pow_nonneg (by linarith : 0≤D) n) (by linarith : 0≤D)) hX]
    _ = _ := by simp [X,Y]; ring

end

end RieszChaos.ProofsB.VarSupPicard
