module
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Basic.Real.Basic
public import MIL.Common

section
variable (R : Type*) [Ring R]

#check (add_assoc : ∀ a b c : R, a + b + c = a + (b + c))
#check (add_comm : ∀ a b : R, a + b = b + a)
#check (zero_add : ∀ a : R, 0 + a = a)
#check (neg_add_cancel : ∀ a : R, -a + a = 0)
#check (mul_assoc : ∀ a b c : R, a * b * c = a * (b * c))
#check (mul_one : ∀ a : R, a * 1 = a)
#check (one_mul : ∀ a : R, 1 * a = a)
#check (mul_add : ∀ a b c : R, a * (b + c) = a * b + a * c)
#check (add_mul : ∀ a b c : R, (a + b) * c = a * c + b * c)

end

section
variable (R : Type*) [CommRing R]
variable (a b c d : R)

example : c * b * a = b * (a * c) := by ring

example : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by ring

example : (a + b) * (a - b) = a ^ 2 - b ^ 2 := by ring

example (hyp : c = d * a + b) (hyp' : b = a * d) : c = 2 * a * d := by
  rw [hyp, hyp']
  ring

end

namespace MyRing
variable {R : Type*} [Ring R]

theorem add_zero (a : R) : a + 0 = a := by rw [add_comm, zero_add]

theorem add_neg_cancel (a : R) : a + -a = 0 := by rw [add_comm, neg_add_cancel]

#check MyRing.add_zero
#check add_zero

end MyRing

namespace MyRing
variable {R : Type*} [Ring R]

theorem neg_add_cancel_left (a b : R) : -a + (a + b) = b := by
  rw [← add_assoc, neg_add_cancel, zero_add]

-- Prove these:
theorem add_neg_cancel_right (a b : R) : a + b + -b = a := by
  rw [add_assoc, add_neg_cancel, add_zero]

theorem add_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  -- 把 b、c 都用上面的 neg_add_cancel_left 还原成 `-a + (a + ·)`
  rw [← neg_add_cancel_left a b]
  rw [← neg_add_cancel_left a c]
  -- 目标：-a + (a + b) = -a + (a + c)，用 h 重写 a + b → a + c
  rw [h]

theorem add_right_cancel {a b c : R} (h : a + b = c + b) : a = c := by
  rw [← add_neg_cancel_right a b]
  rw [← add_neg_cancel_right c b]
  rw [h]

theorem mul_zero (a : R) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← mul_add, add_zero, add_zero]
  rw [add_left_cancel h]

theorem zero_mul (a : R) : 0 * a = 0 := by
  have h : 0 * a + 0 * a = 0 * a + 0 :=by
    rw [← add_mul, zero_add, add_zero]
  rw [add_left_cancel h]

theorem neg_eq_of_add_eq_zero {a b : R} (h : a + b = 0) : -a = b := by
  -- 造一个「左边一样」的等式：a + -a = a + b
  -- （左边 = 0 由 add_neg_cancel，右边 = 0 由 h）
  have h' : a + -a = a + b := by
    rw [add_neg_cancel, h]
  -- 然后用左消去律把前面的 a 消掉，得到 -a = b
  exact add_left_cancel h'

theorem eq_neg_of_add_eq_zero {a b : R} (h : a + b = 0) : a = -b := by
  have h' : a + b = -b + b := by
    rw [h, neg_add_cancel]
  exact add_right_cancel h'

theorem neg_zero : (-0 : R) = 0 := by
  apply neg_eq_of_add_eq_zero
  rw [add_zero]

/-
`neg_zero : (-0 : R) = 0` 的证明思路：

* `apply neg_eq_of_add_eq_zero`：`apply` 是「从结论往回推」——
  把引理的结论 `-a = b` 与当前目标 `-0 = 0` 合一，得到 a := 0、b := 0，
  剩下的子目标就是引理前提在该代入下的实例 `0 + 0 = 0`。
  （`trace_state` 可以看到：`⊢ -0 = 0` → `⊢ 0 + 0 = 0`）
* `rw [add_zero]`：`add_zero : a + 0 = a` 把 `0 + 0` 化成 `0`，
  目标变成 `0 = 0`，`rw` 自动用 `rfl` 关闭。
* 为什么不能直接 `rfl`：`Ring` 里 `Neg.neg` 是抽象运算，`-0` 并不**定义**等于 0，
  必须用定理（`neg_eq_of_add_eq_zero` 来自 `add_left_cancel` 与 `a + -a = 0`）。

等价写法（都验证过）：
-/
example : (-0 : R) = 0 := by exact neg_eq_of_add_eq_zero (by rw [add_zero])
example : (-0 : R) = 0 := neg_eq_of_add_eq_zero (add_zero 0)
example : (-0 : R) = 0 := by simp
example : (-0 : R) = 0 := by
  -- 显式给 R、`_`（Ring 实例）、a = 0、b = 0，剩下的子目标还是 `0 + 0 = 0`
  apply @neg_eq_of_add_eq_zero R _ 0 0
  rw [add_zero]

theorem neg_neg (a : R) : - -a = a := by
  -- `neg_eq_of_add_eq_zero : a + b = 0 → -a = b`，取 a := -a、b := a：
  -- 结论正好是 `-(-a) = a`，前提（剩下的子目标）是 `-a + a = 0`
  apply neg_eq_of_add_eq_zero
  -- `-a + a = 0` 就是 neg_add_cancel
  rw [neg_add_cancel]

end MyRing

-- Examples.
section
variable {R : Type*} [Ring R]

example (a b : R) : a - b = a + -b :=
  sub_eq_add_neg a b

end

example (a b : ℝ) : a - b = a + -b :=
  rfl

example (a b : ℝ) : a - b = a + -b := by
  rfl

namespace MyRing
variable {R : Type*} [Ring R]

theorem self_sub (a : R) : a - a = 0 := by
  -- 先把减法化成加法：a - a = a + -a，再用上面证过的 add_neg_cancel
  rw [sub_eq_add_neg, add_neg_cancel]

theorem one_add_one_eq_two : 1 + 1 = (2 : R) := by
  norm_num

theorem two_mul (a : R) : 2 * a = a + a := by
  rw [← one_add_one_eq_two, add_mul, one_mul]

end MyRing

section
variable (A : Type*) [AddGroup A]

#check (add_assoc : ∀ a b c : A, a + b + c = a + (b + c))
#check (zero_add : ∀ a : A, 0 + a = a)
#check (neg_add_cancel : ∀ a : A, -a + a = 0)

end

section
variable {G : Type*} [Group G]

#check (mul_assoc : ∀ a b c : G, a * b * c = a * (b * c))
#check (one_mul : ∀ a : G, 1 * a = a)
#check (inv_mul_cancel : ∀ a : G, a⁻¹ * a = 1)

namespace MyGroup

theorem mul_inv_cancel (a : G) : a * a⁻¹ = 1 := by
  -- 我们手上只有 `inv_mul_cancel : a⁻¹ * a = 1`（逆在左）和 `mul_assoc`、`one_mul`。
  -- 技巧：先证一个「绕一下」的等式
  --   (a * a⁻¹)⁻¹ * (a * a⁻¹ * (a * a⁻¹)) = 1
  -- 再用它把目标引出来。
  have h : (a * a⁻¹)⁻¹ * (a * a⁻¹ * (a * a⁻¹)) = 1 := by
    -- mul_assoc 把括号挪成 ((a * a⁻¹)⁻¹ * a) * a⁻¹ * (a * a⁻¹)
    -- ← mul_assoc a⁻¹ a 把 a⁻¹ * a 凑出来，用 inv_mul_cancel 消成 1
    rw [mul_assoc, ← mul_assoc a⁻¹ a, inv_mul_cancel, one_mul, inv_mul_cancel]
  -- ← h 把目标换成左边那一坨；再 mul_assoc 把开头的 (a*a⁻¹)⁻¹ * (a*a⁻¹) 用
  -- inv_mul_cancel 消成 1，最后 one_mul
  rw [← h, ← mul_assoc, inv_mul_cancel, one_mul]

-- or
example (a : G) : a * a⁻¹ = 1 := by
  calc
    a * a⁻¹ = 1 * (a * a⁻¹) := by rw [one_mul]
    _ = ((a * a⁻¹)⁻¹ * (a * a⁻¹)) * (a * a⁻¹) := by rw [inv_mul_cancel]
    _ = (a * a⁻¹)⁻¹ * ((a * a⁻¹) * (a * a⁻¹)) := by rw [mul_assoc]
    _ = (a * a⁻¹)⁻¹ * (a * (a⁻¹ * (a * a⁻¹))) := by rw [mul_assoc]
    _ = (a * a⁻¹)⁻¹ * (a * ((a⁻¹ * a) * a⁻¹)) := by rw [← mul_assoc a⁻¹ a]
    _ = (a * a⁻¹)⁻¹ * (a * (1 * a⁻¹)) := by rw [inv_mul_cancel]
    _ = (a * a⁻¹)⁻¹ * (a * a⁻¹) := by rw [one_mul]
    _ = 1 := by rw [inv_mul_cancel]

theorem mul_one (a : G) : a * 1 = a := by
  -- 反过来用 inv_mul_cancel：把 1 写成 a⁻¹ * a，再用 mul_inv_cancel 把 a * a⁻¹ 消掉
  rw [← inv_mul_cancel a, ← mul_assoc, mul_inv_cancel, one_mul]

theorem mul_inv_rev (a b : G) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  -- 把目标右端的 b⁻¹ * a⁻¹ 前面乘个 1，再把这个 1 写成 (a*b)⁻¹ * (a*b)
  -- （← inv_mul_cancel (a*b)）；然后层层用 mul_assoc 把 (a*b) 和相邻的因子配对消去
  rw [← one_mul (b⁻¹ * a⁻¹), ← inv_mul_cancel (a * b), mul_assoc, mul_assoc,
    ← mul_assoc b b⁻¹, mul_inv_cancel, one_mul, mul_inv_cancel, mul_one]

end MyGroup

end
