module

public import ChaosF.Section7.Proofs.OutLongOn
public import ChaosF.Section7.Proofs.OutInnerScale
public import ChaosF.Section7.Proofs.OutInnerTrim
public import ChaosF.Section7.Proofs.OutIsolation

/-! # The two removals on a longer step -/

@[expose] public section
namespace ChaosF.Proofs

open Set S7 Finset Classical

def out_LongFast {N : ℕ} (I : Step N) (Z : ℝ → Config N) (Λ : ℝ) : Prop :=
  ∀ u ∈ Icc I.a I.b,
    ∑ i ∈ univ.filter (fun i => logScale N ^ 2 / 2 ≤ ‖(Z u i).2‖), (1 + ‖(Z u i).2‖) ≤
      Λ * likelihoodScale N

private theorem out_long_both {N : ℕ} (D : Bool → Finset (Fin N)) {p : ℝ}
    (h : ∀ b, ((D b).card : ℝ) ≤ p) :
    ((D true ∪ D false).card : ℝ) ≤ 2*p ∧ ∀ b, D b ⊆ D true ∪ D false := by
  constructor
  · have hu : ((D true ∪ D false).card : ℝ) ≤ (D true).card + (D false).card := by
      exact_mod_cast card_union_le (D true) (D false)
    rw [two_mul]
    exact hu.trans (add_le_add (h true) (h false))
  · rintro (_|_)
    · exact subset_union_right
    · exact subset_union_left

theorem out_long_first {N : ℕ} (hN : 2 ≤ N) (I : Step N) (E : Env) (χ : ℝ → ℝ)
    (Z : ℝ → Config N) (hZ : E.Solution Z) (ht : I.InTime E.T) (hh : 0 < I.h) (hd : 0 < I.d)
    (hp : likelihoodScale N ≤ I.P) (hp' : likelihoodScale N * (I.h / scH N) ≤ I.P)
    (δ B B' : ℝ) (m m' m₁ : ℕ) (hB : 0 < B) (hB' : B' ≤ B) (hm : m' ≤ m)
    (S : Finset (Fin N)) (hS : I.IsContactList E Z δ (B*logScale N^m) m₁ S)
    (hf : out_LongFast I Z (B*logScale N^m))
    (htest : ∀ b, out_LongData I E χ b (Z (I.from' b)) B' (B'*logScale N^m')) :
    let C := 3*(2*(B+(m₁:ℝ)*(4*(3*B)+2*B))+3*B)+B+3*B
    let k := m+m+m+2
    ∃ S₁, I.IsContactList E Z δ (C*logScale N^k) m₁ S₁ ∧
      ∀ A ⊆ S₁, ∀ b, out_LongOn I E χ b (Z (I.from' b)) B' (B'*logScale N^m') A := by
  intro C k
  have hL := mid_logScale_one_le N hN
  have hL0 := zero_le_one.trans hL
  have hP : 0 ≤ I.P := (by unfold likelihoodScale; positivity : 0 ≤ likelihoodScale N).trans hp
  have hp0 : 0 ≤ likelihoodScale N := by unfold likelihoodScale; positivity
  have hl : B'*logScale N^m' ≤ B*logScale N^m :=
    mul_le_mul hB' (pow_le_pow_right₀ hL hm) (by positivity) hB.le
  choose D hD hgood using htest
  obtain ⟨hc,hsub⟩ := out_long_both D hD
  have hcard : ((D true ∪ D false).card : ℝ) ≤
      (4*(3*B*logScale N^m)+2*(B*logScale N^m))*I.P := by
    refine hc.trans ?_
    rw [← mul_assoc]
    have hp₀ : 0 ≤ likelihoodScale N * (I.h / scH N) := by unfold scH powScale; positivity
    exact mul_le_mul (by linarith [show 0 ≤ B*logScale N^m by positivity]) hp' hp₀ (by positivity)
  obtain ⟨S₁, _, hdis, hsrc⟩ := contact_list_remove_weight I E Z hZ ht hh hd δ
    (B*logScale N^m) (3*B*logScale N^m) (4*(3*B*logScale N^m)+2*(B*logScale N^m))
    (by positivity) (by positivity) (by positivity) m₁ S _ hS hcard hp
    (fun u hu => (hf u hu).trans (mul_le_mul_of_nonneg_right
      (by linarith [show 0 ≤ B*logScale N^m by positivity]) hp0))
  have hbound := (out_inner_budget _ B (3*B) B hL hB (by positivity) hB m m m m₁).2.2
  exact ⟨S₁, out_long_contact_mono I E Z S₁ m₁ le_rfl hbound hP hh.le hd hsrc,
    fun A hA b => hgood b A (fun i hi => mem_compl.mpr fun hi' =>
      Finset.disjoint_left.mp hdis (hA hi) (hsub b hi'))⟩


theorem out_long_select (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf c B B' : ℝ)
    (m m' m₁ : ℕ) (hc : 0 < c) (hB : 0 < B) (hB' : B' ≤ B) (hm : m' ≤ m) :
    ∃ C : ℝ, B ≤ C ∧ ∃ k N₀ : ℕ, m ≤ k ∧ ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N ≥ N₀, 2 ≤ N → ∀ I : Step N, I.Scales → I.d = scd1 N → I.InTime T →
      likelihoodScale N ≤ I.P → likelihoodScale N * (I.h / scH N) ≤ I.P →
      ∀ Z : ℝ → Config N, E.Solution Z →
      let δ := (N:ℝ)^(-c)*I.d
      ∀ S, I.IsContactList E Z δ (B*logScale N^m) m₁ S →
      out_LongFast I Z (B*logScale N^m) →
      (∀ b, out_LongData I E χ b (Z (I.from' b)) B' (B'*logScale N^m')) →
      ∃ S₁ S₀, out_LongCut I E χ Z δ C (C*logScale N^k) m₁ S₁ S₀ := by
  let D := 3*(2*(B+(m₁:ℝ)*(4*(3*B)+2*B))+3*B)+B+3*B
  let l := m+m+m+2
  have hBD : B ≤ D := by
    unfold D
    exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  have hD := hB.trans_le hBD
  obtain ⟨A,hA,j,n₁,hmiss⟩ := miss_sum_proof χ hχ T pad Cf cf D l m₁
  obtain ⟨K,hK,r,n₂,hiso⟩ := out_isolation_cost T pad Cf cf D c hc l m₁
  obtain ⟨n₃,hsmall⟩ := cap_small_power c (1/8) hc (by norm_num)
  let F := D+K
  let f := l+r
  let C := 3*(2*(D+(m₁:ℝ)*(4*F+2*A))+F)+D+F
  let k := l+f+j+2
  have hF : 0 < F := by unfold F; positivity
  have hDC : D ≤ C := by
    unfold C
    exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right hF.le)
  refine ⟨C, hBD.trans hDC, k, max n₁ (max n₂ n₃), by unfold k l; omega, ?_⟩
  intro E hE he N hn hN I hs hd ht hp hp' Z hZ δ S hS hf htest
  have htE : I.InTime E.T := he.symm ▸ ht
  obtain ⟨hh,_,hd₀,_,_⟩ := miss_step_scales I hN hs
  have hL := mid_logScale_one_le N hN
  have hL0 := zero_le_one.trans hL
  have hp0 : 0 ≤ likelihoodScale N := by unfold likelihoodScale; positivity
  have hP := hp0.trans hp
  obtain ⟨S₁, hsrc, hgood⟩ := out_long_first hN I E χ Z hZ htE hh hd₀ hp hp' δ B B' m m' m₁
    hB hB' hm S hS hf htest
  have hδ : δ ≤ I.d/8 := (mul_le_mul_of_nonneg_right (hsmall N (by omega)) hd₀.le).trans_eq (by ring)
  have hM := hmiss E hE he N (by omega) hN I hs ht Z hZ δ S₁ hδ hsrc
  have hB'D := hB'.trans hBD
  have hl : B'*logScale N^m' ≤ D*logScale N^l :=
    mul_le_mul hB'D (pow_le_pow_right₀ hL (by unfold l; omega)) (by positivity) hD.le
  have htest₁ (S' : Finset (Fin N)) (ha : S' ⊆ S₁) (b : Bool) :=
    out_long_on_mono I E χ b _ hE htE hN hh hB'D hl (hgood S' ha b)
  let Bad (b : Bool) := S₁.filter fun i =>
    (∃ j ∈ S₁, j ≠ i ∧ Small E I b (Z (I.from' b) i) (Z (I.from' b) j)) ∧ ¬ Isolated E I Z S₁ i
  obtain ⟨hbad,hbadsub⟩ := out_long_both Bad (fun b =>
    hiso E hE he N (by omega) hN I hs hd ht Z hZ S₁ hsrc b (htest₁ S₁ subset_rfl b).small)

  have hBF : B*logScale N^m ≤ F*logScale N^f :=
    mul_le_mul (hBD.trans (le_add_of_nonneg_right hK.le))
      (pow_le_pow_right₀ hL (by unfold f l; omega)) (by positivity) hF.le
  have hKF : K*logScale N^r ≤ F*logScale N^f :=
    mul_le_mul (le_add_of_nonneg_left hD.le) (pow_le_pow_right₀ hL (by unfold f; omega))
      (by positivity) hF.le
  have hbad' : ((Bad true ∪ Bad false).card : ℝ) ≤ 4*(F*logScale N^f)*I.P := by
    refine hbad.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ F*logScale N^f by positivity]) hP
  obtain ⟨S₀,hsub,hdis,hcontact,hrow⟩ := out_inner_trim hN I E χ hχ hE htE hs Z hZ S₁
    δ (D*logScale N^l) (F*logScale N^f) (A*logScale N^j) m₁ hsrc hp
    (by positivity) (by positivity) (by positivity)
    (fun u hu => (hf u hu).trans (mul_le_mul_of_nonneg_right hBF hp0)) hM _ hbad'
  obtain ⟨h₁,_,h₀⟩ := out_inner_budget _ D F A hL hD hF hA l f j m₁
  refine ⟨S₁,S₀, out_long_contact_mono I E Z S₁ m₁ le_rfl h₁ hP hh.le hd₀ hsrc, hsub,
    out_long_contact_mono I E Z S₀ m₁ le_rfl h₀ hP hh.le hd₀ hcontact,
    fun S' ha b => out_long_on_mono I E χ b _ hE htE hN hh hDC h₁ (htest₁ S' ha b), ?_, hrow⟩
  intro b i hi j hj hij hijsmall
  by_contra hno
  exact Finset.disjoint_left.mp hdis hi (hbadsub b
    (mem_filter.mpr ⟨hsub hi, ⟨j,hsub hj,hij.symm,hijsmall⟩, hno⟩))

end ChaosF.Proofs
