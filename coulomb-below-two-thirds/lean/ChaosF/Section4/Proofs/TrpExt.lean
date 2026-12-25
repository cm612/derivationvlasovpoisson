module
public import ChaosF.Section4.Proofs.TrpExtA
public import ChaosF.Section4.Proofs.PriceExteriorTests

/-! # `triple_sum_test`: the exterior test K4 at the radius `d♭ = Step.dFlat N` (helper prefix `trp_`)

A copy of `price_exterior_tests` with the radius `I.d` replaced by `Step.dFlat N`. -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 700000 in
/-- **K4 (exterior test at `d♭`).** For every source list `S`, outside a set `D` of card `≤ C L^m p`,
the single-source exterior impulse at radius `d♭` is bounded by its far envelope plus `C L^m h a0(d♭)`,
simultaneously for all source lists `S'`. -/
theorem trp_ext (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N ≥ N₀, 2 ≤ N → ∀ I : Step N, I.Inner → I.InTime T → ∀ back (S : Finset (Fin N)),
      ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f (I.from' back) N) G ∧
        ∀ Z ∈ G, (∑ i, priceExtS I E χ (Step.dFlat N) back S Z i ^ 2) ≤ C * logScale N ^ m * I.h ∧
          (∀ i, priceExtS I E χ (iv_r N) back S Z i ≤ C * logScale N ^ m * I.h * a0 (Step.dFlat N) N) ∧
          ∃ D : Finset (Fin N), (D.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
            ∀ i ∉ D, ∀ S' : Finset (Fin N),
              priceExtS I E χ (Step.dFlat N) back S' Z i ≤
                priceExtS I E χ (iv_r N) back S' Z i + C * logScale N ^ m * I.h * a0 (Step.dFlat N) N := by
  classical
  by_cases hCf : 0<Cf
  swap
  · exact ⟨1,one_pos,0,0,fun E hE => (hCf hE.data.C_pos).elim⟩
  obtain ⟨ζ₀,hζ₀⟩ := exists_cutoff
  obtain ⟨Λ,hΛ,K,n₁,hall⟩ := iv_all hχ hζ₀ (T:=T) (pad:=pad) (cf:=cf) hCf trp_dflat_exponents ha
  obtain ⟨n₂,hcore⟩ := trp_core_flat
  obtain ⟨n₃,hn₃⟩ := exists_nat_ge (32+2*Cf)
  let C := 1802*(Λ+1)
  have hC : 0<C := by unfold C; linarith
  refine ⟨C,hC,K+5,max n₁ (max n₂ n₃),?_⟩
  intro E hE hT N hN hN2 I hI ht back S
  have ht' : I.InTime E.T := hT.symm ▸ ht
  have hIs : I.Scales := Or.inl hI
  obtain ⟨hh,hh1,_,_,_⟩ := miss_step_scales I hN2 hIs
  obtain ⟨ha₀,hb₀,htime,hlen⟩ := price_step_ends ht back
  let s := I.from' back
  let t := I.to' back
  let r := iv_r N
  let M := (N:ℝ)^5
  let n := iu_n N
  let A := a0 (Step.dFlat N) N
  let L := logScale N
  have hL : 1≤L := eib_L_ge_one hN2
  have hL0 : 0≤L := by linarith
  have hM : 0≤M := by unfold M; positivity
  have hΛ0 : 0≤Λ := by linarith
  have hLK : 1≤L^K := one_le_pow₀ hL
  have hnL : (n:ℝ)≤30*L := eib_iu_n_le hN2
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hq : 0≤charge N := by unfold charge; positivity
  have hbig : 32+2*Cf≤(N:ℝ) := hn₃.trans (by exact_mod_cast (show n₃≤N by omega))
  have he : 0<E.ε N := Real.rpow_pos_of_pos hN0 _
  have hed : E.ε N≤(Step.dFlat N)/16 := hcore N (by omega) hN2 E.β hE.beta
  have hhexp : I.h=(N:ℝ)^(-(260880*eta)) := by rw [hI.1]; unfold scH powScale; push_cast; ring_nf
  have hdexp : (Step.dFlat N)=(N:ℝ)^(-(378559*eta)) := trp_dflat_eq (by omega)
  have hd : 0<(Step.dFlat N) := by rw [hdexp]; exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _
  obtain ⟨hp,hdN,hdr,hrN,hwr,hwd,hw3,hwM⟩ := fin_facts hN2 trp_dflat_exponents.d_le trp_dflat_exponents.core trp_dflat_exponents.h_pos
  rw [←hdexp] at hdN hdr hwd
  rw [←hhexp] at hw3
  have hr : 0<r := (inv_pos.mpr hN0).trans_le hrN
  have her : E.ε N≤r/16 := by linarith
  have hA : 0≤A := by change 0≤r+charge N/(Step.dFlat N)^2; exact add_nonneg hr.le (div_nonneg hq (sq_nonneg _))
  have hAr : r≤A := by unfold A a0; exact le_add_of_nonneg_right (by positivity)
  have hdζ : outForce χ ζ₀ (E.ε N) (Step.dFlat N)=outForce χ E.ζ (E.ε N) (Step.dFlat N) := price_ext_profile_indep _ _ _ hχ hζ₀ hE.cut _ _ he hd hed
  have hrζ : outForce χ ζ₀ (E.ε N) r=outForce χ E.ζ (E.ε N) r := price_ext_profile_indep _ _ _ hχ hζ₀ hE.cut _ _ he hr her
  by_cases hst : s=t
  · refine ⟨Set.univ,⟨MeasurableSet.univ,by simp⟩,?_⟩
    intro Z _
    have hzero (R : ℝ) (S' : Finset (Fin N)) (i : Fin N) : priceExtS I E χ R back S' Z i=0 := by
      unfold priceExtS priceDyadS id_int
      have heq : I.to' back=I.from' back := hst.symm
      simp [heq]
    simp only [hzero,zero_pow (by norm_num : (2:ℕ)≠0),sum_const_zero,zero_add]
    refine ⟨by positivity,fun _ => by positivity,∅,by simp; positivity,fun _ _ _ => by positivity⟩
  obtain ⟨G,hGm,hGμ,hGood⟩ := hall E.f (hT ▸ hE.data) E.φ (hT ▸ hE.flow) E.β hE.beta N (by omega) hN2
    s ha₀ t hb₀ hst (by simpa only [←hhexp] using hlen) S
  refine ⟨G,⟨hGm,by change (Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw E.f s)) Gᶜ ≤ _; simpa only [one_mul,neg_mul] using hGμ⟩,?_⟩
  intro Z hZG
  obtain ⟨hlev,D,hD,hnear⟩ := hGood Z hZG
  let Y := priceExtRow I E χ (Step.dFlat N) back S Z
  let Yr := priceExtRow I E χ r back S Z
  have hm (R : ℝ) (hR : 0<R) (S' : Finset (Fin N)) (i : Fin N) : Measurable (fun v => priceExtRow I E χ R back S' Z v i) := by
    unfold priceExtRow Step.path
    exact ro_row_meas hχ hE.cut hE.data hE.flow (hT.symm ▸ ha₀) (hT.symm ▸ hb₀) (d:=R) he Z S' i
  have hbd (R : ℝ) (hR : 0<R) (hRN : (N:ℝ)⁻¹≤R) (S' : Finset (Fin N)) (v : ℝ) (i : Fin N) :
      ‖priceExtRow I E χ R back S' Z v i‖≤M := price_ext_row_bound I E hE ht' hN2 hbig χ hχ R hR hRN he back S' Z i v
  have hcong (R : ℝ) (i : Fin N) (m k : ℕ) (hk : k < 2^m) :
      id_int (fun u => priceExtRow I E χ R back S Z u i) s t m k =
        id_int (fun u => outRow (outForce χ E.ζ (E.ε N) R) E.f u (fun j => I.path E back u (Z j)) S i) s t m k :=
    eib_id_congr hk (fun u hu => by unfold priceExtRow; dsimp only; rw [ro_id (show u∈uIcc (I.from' back) (I.to' back) from hu)])
  have hlev' (m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n) (k : ℕ) (hk : k < 2^m) :=
    hlev m hm1 hmn k hk
  have h1 (m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n) (k : ℕ) (hk : k < 2^m) (i : Fin N) :
      ‖id_int (fun u => Y u i) s t m k‖≤Λ*(likelihoodScale N*charge N/(Step.dFlat N)^2)*((1/2:ℝ)^m*|t-s|) := by
    have H := (hlev' m hm1 hmn k hk).1 i
    rw [←hdexp] at H
    rw [show coreRadius E.β N=E.ε N from rfl,hdζ] at H
    exact (congrArg norm (hcong (Step.dFlat N) i m k hk)).le.trans H
  have h2 (m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n) (k : ℕ) (hk : k < 2^m) :
      ∑ i,‖id_int (fun u => Y u i) s t m k‖^2≤Λ*L^3*((1/2:ℝ)^m*|t-s|) := by
    have H := (hlev' m hm1 hmn k hk).2.1
    rw [←hdexp,show coreRadius E.β N=E.ε N from rfl,hdζ] at H
    unfold Y
    simp_rw [hcong (Step.dFlat N) _ m k hk]
    exact H
  have h3 (m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n) (k : ℕ) (hk : k < 2^m) (i : Fin N) :
      ‖id_int (fun u => Yr u i) s t m k‖≤Λ*r*((1/2:ℝ)^m*|t-s|) := by
    have H := (hlev' m hm1 hmn k hk).2.2.1 i
    rw [show coreRadius E.β N=E.ε N from rfl,hrζ] at H
    exact (congrArg norm (hcong r i m k hk)).le.trans H
  have hsqR (m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n) (k : ℕ) (hk : k < 2^m) :
      ∑ i,‖id_int (fun u => Yr u i) s t m k‖^2≤(N:ℝ)*(Λ*r)^2*I.h*((1/2:ℝ)^m*|t-s|) := by
    have hcell : (1/2:ℝ)^m*|t-s|≤I.h := (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))).trans hlen
    calc
      _ ≤ ∑ _i : Fin N,(Λ*r*((1/2:ℝ)^m*|t-s|))^2 := sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h3 m hm1 hmn k hk i) _
      _ = (N:ℝ)*(Λ*r*((1/2:ℝ)^m*|t-s|))^2 := by simp
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hcell (show 0≤(N:ℝ)*(Λ*r)^2*((1/2:ℝ)^m*|t-s|) by positivity)
        nlinarith
  have hy := price_dyad_s Y (hm (Step.dFlat N) hd S) hM (hbd (Step.dFlat N) hd hdN S)
    (fun i x y => ig_ii (hm (Step.dFlat N) hd S i) (fun v _ => hbd (Step.dFlat N) hd hdN S v i))
    s t I.h hh hlen n (fun _ => Λ*(likelihoodScale N*charge N/(Step.dFlat N)^2)) (fun _ => by positivity) (show 0≤Λ*L^3 by positivity) h1 h2
  have hyr := price_dyad_s Yr (hm r hr S) hM (hbd r hr hrN S)
    (fun i x y => ig_ii (hm r hr S i) (fun v _ => hbd r hr hrN S v i))
    s t I.h hh hlen n (fun _ => Λ*r) (fun _ => by positivity) (show 0≤(N:ℝ)*(Λ*r)^2*I.h by positivity) h3 hsqR
  have htail : M*(1/2:ℝ)^n≤((N:ℝ)^15)⁻¹ := hwM
  have htail2 : 2*(N:ℝ)*(M*(1/2:ℝ)^n*|t-s|)^2≤I.h := by
    have hA := mul_le_mul htail hlen (abs_nonneg _) (by positivity : 0≤((N:ℝ)^15)⁻¹)
    have h := pow_le_pow_left₀ (by positivity : 0≤M*(1/2:ℝ)^n*|t-s|) hA 2
    have hw := mul_le_mul_of_nonneg_right hw3 hh.le
    nlinarith [mul_le_mul_of_nonneg_left h (show 0≤2*(N:ℝ) by positivity)]
  have hL5 : 1≤L^5 := one_le_pow₀ hL
  have hLK5 : L^5≤L^(K+5) := pow_le_pow_right₀ hL (by omega)
  have hybound : 2*(n:ℝ)^2*(Λ*L^3)*|t-s|≤1800*Λ*L^5*I.h := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg n) hnL 2
    have h2 := mul_le_mul h1 hlen (abs_nonneg _) (by positivity : 0≤(30*L)^2)
    nlinarith [mul_le_mul_of_nonneg_left h2 (show 0≤2*Λ*L^3 by positivity)]
  refine ⟨?_,?_,D,?_,?_⟩
  · change ∑ i,priceDyadS Y M s t n i^2≤_
    refine hy.2.2.trans ((add_le_add hybound htail2).trans ?_)
    have h1 : I.h≤L^5*I.h := le_mul_of_one_le_left hh.le hL5
    calc
      _ ≤ (1800*Λ+1)*L^5*I.h := by linarith
      _ ≤ (1800*Λ+1)*L^(K+5)*I.h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLK5 (by positivity)) hh.le
      _ ≤ _ := by unfold C L; gcongr; linarith
  · intro i
    change priceDyadS Yr M s t n i≤_
    refine (hyr.2.1 i).trans ?_
    have htail' := mul_le_mul htail hlen (abs_nonneg _) (by positivity : 0≤((N:ℝ)^15)⁻¹)
    have htailr := htail'.trans (mul_le_mul_of_nonneg_right hwr hh.le)
    have h1 := mul_le_mul_of_nonneg_left hlen (by positivity : 0≤Λ*r)
    calc
      _ ≤ (Λ+1)*I.h*r := by linarith
      _ ≤ C*L^(K+5)*I.h*A := by
        have hc : Λ+1≤C := by unfold C; linarith
        have hCL : Λ+1≤C*L^(K+5) := hc.trans (le_mul_of_one_le_right hC.le (one_le_pow₀ hL))
        exact mul_le_mul (mul_le_mul_of_nonneg_right hCL hh.le) hAr hr.le (by positivity)
  · refine hD.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul (show Λ≤C by unfold C; linarith) (pow_le_pow_right₀ hL (by omega)) (by positivity) hC.le) (by positivity)
  · intro i hi S'
    have hnR := hnear i hi
    rw [←hdexp,show coreRadius E.β N=E.ε N from rfl,hdζ,hrζ,←hhexp] at hnR
    have hQ : ∫ v in uIoc s t,‖priceExtRow I E χ (Step.dFlat N) back S' Z v i-priceExtRow I E χ r back S' Z v i‖ ≤ Λ*L^K*I.h*A :=
      (price_ext_near_compare I E hE ht' χ hχ r (Step.dFlat N) hr hd he back S' Z i).trans (by
        convert hnR using 1
        · rfl
        · unfold A a0 iv_r L
          ring)
    have hc := price_dyad_compare (priceExtRow I E χ (Step.dFlat N) back S' Z) (priceExtRow I E χ r back S' Z) M s t n i
      (hm (Step.dFlat N) hd S' i) (hm r hr S' i) (fun v => hbd (Step.dFlat N) hd hdN S' v i) (fun v => hbd r hr hrN S' v i) _ hQ
    refine hc.trans ?_
    apply add_le_add le_rfl
    calc
      _ ≤ (30*L)*(Λ*L^K*I.h*A) := mul_le_mul_of_nonneg_right hnL (by positivity)
      _ = 30*Λ*L^(K+1)*I.h*A := by rw [pow_succ]; ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (show 30*Λ≤C by unfold C; linarith) (pow_le_pow_right₀ hL (by omega)) (by positivity) hC.le) hh.le) hA
end ChaosF.Proofs
