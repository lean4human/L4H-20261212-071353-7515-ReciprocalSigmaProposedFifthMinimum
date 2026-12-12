import Target

open ArithmeticFunction Finset
open scoped ArithmeticFunction.zeta

private def SigmaFifth.total (n : ℕ) : ℚ :=
  ∑ d ∈ n.divisors, 1 / (sigma 1 d : ℚ)

private theorem SigmaFifth.total_mul {m n : ℕ} (h : m.Coprime n) :
    SigmaFifth.total (m * n) = SigmaFifth.total m * SigmaFifth.total n := by
  let reciprocal : ArithmeticFunction ℚ := (ζ : ArithmeticFunction ℚ).pdiv (sigma 1)
  have htotal (n : ℕ) : SigmaFifth.total n = (reciprocal * ζ) n := by
    rw [coe_mul_zeta_apply]
    apply sum_congr rfl
    intro d hd
    have hd0 := (Nat.pos_of_mem_divisors hd).ne'
    simp [reciprocal, pdiv_apply, zeta_apply_ne hd0]
  have hrec : reciprocal.IsMultiplicative :=
    isMultiplicative_zeta.natCast.pdiv isMultiplicative_sigma.natCast
  simpa only [htotal] using (hrec.mul isMultiplicative_zeta.natCast).map_mul_of_coprime h

private theorem SigmaFifth.total_pow {p : ℕ} (hp : p.Prime) (a : ℕ) :
    SigmaFifth.total (p ^ a) =
      ∑ i ∈ range (a + 1), 1 / ((∑ j ∈ range (i + 1), p ^ j : ℕ) : ℚ) := by
  unfold SigmaFifth.total
  rw [Nat.sum_divisors_prime_pow hp]
  simp only [sigma_one_apply_prime_pow hp]

private theorem SigmaFifth.witness_total :
    SigmaFifth.total 950542574818669103079134726400 =
      134818733713199500188786653 / 26958856675447167793496064 := by
  change SigmaFifth.total
    (2 ^ 8 * (3 ^ 4 * (5 ^ 2 * (7 ^ 2 * (11 ^ 1 * (13 ^ 1 * (17 ^ 1 *
      (19 ^ 1 * (23 ^ 1 * (29 ^ 1 * (31 ^ 1 * (37 ^ 1 * (41 ^ 1 * (43 ^ 1 *
      (47 ^ 1 * (53 ^ 1 * (59 ^ 1 * (61 ^ 1 * 67 ^ 1)))))))))))))))))) = _
  repeat rw [SigmaFifth.total_mul (by decide)]
  rw [SigmaFifth.total_pow (by decide : Nat.Prime 2),
    SigmaFifth.total_pow (by decide : Nat.Prime 3),
    SigmaFifth.total_pow (by decide : Nat.Prime 5),
    SigmaFifth.total_pow (by decide : Nat.Prime 7),
    SigmaFifth.total_pow (by decide : Nat.Prime 11),
    SigmaFifth.total_pow (by decide : Nat.Prime 13),
    SigmaFifth.total_pow (by decide : Nat.Prime 17),
    SigmaFifth.total_pow (by decide : Nat.Prime 19),
    SigmaFifth.total_pow (by decide : Nat.Prime 23),
    SigmaFifth.total_pow (by decide : Nat.Prime 29),
    SigmaFifth.total_pow (by decide : Nat.Prime 31),
    SigmaFifth.total_pow (by decide : Nat.Prime 37),
    SigmaFifth.total_pow (by decide : Nat.Prime 41),
    SigmaFifth.total_pow (by decide : Nat.Prime 43),
    SigmaFifth.total_pow (by decide : Nat.Prime 47),
    SigmaFifth.total_pow (by decide : Nat.Prime 53),
    SigmaFifth.total_pow (by decide : Nat.Prime 59),
    SigmaFifth.total_pow (by decide : Nat.Prime 61),
    SigmaFifth.total_pow (by decide : Nat.Prime 67)]
  norm_num [Finset.sum_range_succ]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  change IsLeast {k : ℕ | 0 < k ∧ ⌊SigmaFifth.total k⌋ = (5 : ℤ)}
    1188178218523336378848918408000 at h
  have hw : 950542574818669103079134726400 ∈
      {k : ℕ | 0 < k ∧ ⌊SigmaFifth.total k⌋ = (5 : ℤ)} := by
    refine ⟨by decide, Int.floor_eq_iff.mpr ?_⟩
    rw [SigmaFifth.witness_total]
    norm_num
  have hle := h.2 hw
  exact (by decide : ¬ (1188178218523336378848918408000 : ℕ) ≤
    950542574818669103079134726400) hle
