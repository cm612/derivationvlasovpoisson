module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

namespace ChaosF.Proofs
open MeasureTheory Set
open scoped ENNReal

theorem two_visit_mean_bound_proof {Ω A : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] [Fintype A]
    (t : A  →  ℝ) (V : A  →  Set Ω) {y K D2 ν₁ : ℝ} (hy : 0 < y) (hD2 : 0 < D2) (hK : 0  ≤  K) (hν₁ : 0  ≤  ν₁)
    (hpair : ∀ a b, t a ≠ t b  →  ν (V a ∩ V b)  ≤  ENNReal.ofReal (K * y ^ 6 / |t a - t b| ^ 3))
    (hcount : ∀ a, ∀ k : ℕ, ((Finset.univ.filter (fun b => D2 / 2 * 2 ^ k  ≤  |t a - t b| ∧
        |t a - t b| < D2 / 2 * 2 ^ (k + 1))).card : ℝ)  ≤  ν₁ * (D2 / 2 * 2 ^ k)) :
    ∑ a, ∑ b  ∈  Finset.univ.filter (fun b => D2 / 2  ≤  |t a - t b|), ν (V a ∩ V b)  ≤ 
      ENNReal.ofReal ((Fintype.card A : ℝ) * ν₁ * K * y ^ 6 * (16 / (3 * D2 ^ 2))) := by
  classical
  let l := fun k : ℕ=>D2/2*2^k
  have hl (k:ℕ) : 0<l k := by positivity
  have hlmono : Monotone l := fun i j h =>mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) (by positivity)
  have hcover (d:ℝ) (hd:D2/2 ≤ d) : ∃ k:ℕ,l k ≤ d ∧ d<l (k+1) := by
    have he : ∃ k:ℕ,d<l k := by
      obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (d/(D2/2)) (by norm_num : (1:ℝ)<2)
      exact ⟨k,by have := (div_lt_iff₀ (by positivity : 0<D2/2)).mp hk; simpa [l,mul_comm] using this⟩
    have hn := Nat.find_spec he
    have hne : Nat.find he≠0 := by
      intro hh
      rw [hh] at hn
      simp [l] at hn
      linarith
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
    refine ⟨k,?_,by simpa [hk] using hn⟩
    exact not_lt.mp (Nat.find_min he (by omega))
  have hrow (a:A) :
      ∑ b  ∈  Finset.univ.filter (fun b=>D2/2 ≤ |t a-t b|),ν (V a∩V b)  ≤ 
      ENNReal.ofReal (ν₁*K*y^6*(16/(3*D2^2))) := by
    let F := Finset.univ.filter (fun b=>D2/2 ≤ |t a-t b|)
    let shell := fun k : ℕ=>Finset.univ.filter (fun b=> l k ≤ |t a-t b| ∧ |t a-t b|<l (k+1))
    have hc (b : F) : ∃ k:ℕ, b.val ∈ shell k := by
      obtain ⟨k,hk⟩ := hcover |t a-t b.val| (Finset.mem_filter.mp b.property).2
      exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩
    choose idx hidx using hc
    let I := F.attach.image idx
    have heq : F=I.biUnion shell := by
      ext b
      constructor
      · intro hb
        exact Finset.mem_biUnion.mpr ⟨idx ⟨b,hb⟩,Finset.mem_image_of_mem idx (Finset.mem_attach _ _),hidx ⟨b,hb⟩⟩
      · intro hb
        obtain ⟨k,hk,hb'⟩ := Finset.mem_biUnion.mp hb
        have hd := (hlmono (Nat.zero_le k)).trans (Finset.mem_filter.mp hb').2.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [l] using hd⟩
    have hdisj : Set.PairwiseDisjoint (↑I : Set ℕ) shell := by
      intro i hi j hj hij
      rw [Function.onFun,Finset.disjoint_left]
      intro b hb hb'
      have h1 := (Finset.mem_filter.mp hb).2
      have h2 := (Finset.mem_filter.mp hb').2
      rcases lt_or_gt_of_ne hij with h|h
      · exact (not_lt_of_ge ((hlmono (by omega : i+1 ≤ j)).trans h2.1)) h1.2
      · exact (not_lt_of_ge ((hlmono (by omega : j+1 ≤ i)).trans h1.1)) h2.2
    let C := ν₁*K*y^6*(4/D2^2)
    have hC : 0 ≤ C := by positivity
    have hshell (k:ℕ) : ∑ b ∈ shell k,ν (V a∩V b)  ≤  ENNReal.ofReal (C*(1/4:ℝ)^k) := by
      have hcard : ((shell k).card:ℝ) ≤ ν₁*l k := hcount a k
      calc
        _  ≤  ∑ b ∈ shell k,ENNReal.ofReal (K*y^6/(l k)^3) := by
          apply Finset.sum_le_sum
          intro b hb
          have hd := (Finset.mem_filter.mp hb).2.1
          have hne : t a≠t b := by intro h; rw [h,sub_self,abs_zero] at hd; linarith [hl k]
          exact (hpair a b hne).trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)))
        _ = ENNReal.ofReal (((shell k).card:ℝ)*(K*y^6/(l k)^3)) := by
          rw [Finset.sum_const,nsmul_eq_mul,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity)]
        _  ≤  ENNReal.ofReal (ν₁*l k*(K*y^6/(l k)^3)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard (by positivity))
        _ = _ := by
          congr 1
          dsimp [C,l]
          rw [div_pow]
          field_simp
          simp only [←pow_mul,one_pow]
          rw [mul_comm k 2,pow_mul]
          norm_num <;> ring
    change ∑ b ∈ F,ν (V a∩V b) ≤ _
    rw [heq,Finset.sum_biUnion hdisj]
    refine (Finset.sum_le_sum (fun k _=>hshell k)).trans ?_
    rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _=>by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [←Finset.mul_sum]
    have h := (summable_geometric_of_lt_one (r:=(1/4:ℝ)) (by norm_num) (by norm_num)).sum_le_tsum I (fun _ _=>by positivity)
    rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1/4:ℝ)<1)] at h
    calc
      _  ≤  C*(4/3) := mul_le_mul_of_nonneg_left (by linarith) hC
      _ = _ := by unfold C; ring
  calc
    _  ≤  ∑ a : A,ENNReal.ofReal (ν₁*K*y^6*(16/(3*D2^2))) := Finset.sum_le_sum (fun a _=>hrow a)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity)]; congr 1; ring

end ChaosF.Proofs
