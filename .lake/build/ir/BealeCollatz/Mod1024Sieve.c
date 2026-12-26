// Lean compiler output
// Module: BealeCollatz.Mod1024Sieve
// Imports: public import Init public import BealeCollatz.Definitions public import Mathlib.Tactic
#include <lean/lean.h>
#if defined(__clang__)
#pragma clang diagnostic ignored "-Wunused-parameter"
#pragma clang diagnostic ignored "-Wunused-label"
#elif defined(__GNUC__) && !defined(__CLANG__)
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#ifdef __cplusplus
extern "C" {
#endif
static lean_object* lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__9;
static lean_object* lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__1;
static lean_object* lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__8;
static lean_object* lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__20;
static lean_object* lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__0;
static lean_object* lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__5;
static lean_object* lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__17;
static lean_object* lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__22;
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_runMod1024Sieve___boxed(lean_object*);
static lean_object* lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__4;
lean_object* lean_string_length(lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
static lean_object* lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__7;
static lean_object* lp_beale_x2dcollatz_BealeCollatz_instReprSieveState___closed__0;
lean_object* l_Nat_reprFast(lean_object*);
static lean_object* lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__21;
static lean_object* lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__2;
LEAN_EXPORT uint8_t lp_beale_x2dcollatz_BealeCollatz_instDecidableEqSieveState(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_instDecidableEqSieveState_decEq___boxed(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
static lean_object* lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__13;
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_sieveCollatzIter___boxed(lean_object*, lean_object*);
static lean_object* lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__10;
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_runMod1024Sieve(lean_object*);
static lean_object* lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__19;
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_advanceSieveStep(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_instReprSieveState;
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_advanceSieveStep___boxed(lean_object*, lean_object*);
lean_object* lean_nat_pow(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_beale_x2dcollatz_BealeCollatz_instDecidableEqSieveState_decEq(lean_object*, lean_object*);
static lean_object* lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__15;
static lean_object* lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__6;
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Bool_repr___redArg(uint8_t);
lean_object* lean_nat_mul(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_strip2Fuel___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_strip2Fuel(lean_object*, lean_object*);
static lean_object* lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__11;
static lean_object* lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__18;
static lean_object* lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__16;
static lean_object* lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__12;
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_sieveCollatzIter(lean_object*, lean_object*);
static lean_object* lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__14;
lean_object* lean_nat_add(lean_object*, lean_object*);
static lean_object* lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__3;
lean_object* lp_beale_x2dcollatz_BealeCollatz_collatzStep(lean_object*);
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_instDecidableEqSieveState___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_strip2Fuel(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; uint8_t x_4; 
x_3 = lean_unsigned_to_nat(0u);
x_4 = lean_nat_dec_eq(x_1, x_3);
if (x_4 == 1)
{
lean_object* x_5; 
x_5 = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(x_5, 0, x_3);
lean_ctor_set(x_5, 1, x_2);
return x_5;
}
else
{
lean_object* x_6; lean_object* x_7; uint8_t x_8; 
x_6 = lean_unsigned_to_nat(2u);
x_7 = lean_nat_mod(x_2, x_6);
x_8 = lean_nat_dec_eq(x_7, x_3);
lean_dec(x_7);
if (x_8 == 0)
{
lean_object* x_9; 
x_9 = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(x_9, 0, x_3);
lean_ctor_set(x_9, 1, x_2);
return x_9;
}
else
{
lean_object* x_10; lean_object* x_11; lean_object* x_12; lean_object* x_13; uint8_t x_14; 
x_10 = lean_unsigned_to_nat(1u);
x_11 = lean_nat_sub(x_1, x_10);
x_12 = lean_nat_shiftr(x_2, x_10);
lean_dec(x_2);
x_13 = lp_beale_x2dcollatz_BealeCollatz_strip2Fuel(x_11, x_12);
lean_dec(x_11);
x_14 = !lean_is_exclusive(x_13);
if (x_14 == 0)
{
lean_object* x_15; lean_object* x_16; 
x_15 = lean_ctor_get(x_13, 0);
x_16 = lean_nat_add(x_15, x_10);
lean_dec(x_15);
lean_ctor_set(x_13, 0, x_16);
return x_13;
}
else
{
lean_object* x_17; lean_object* x_18; lean_object* x_19; lean_object* x_20; 
x_17 = lean_ctor_get(x_13, 0);
x_18 = lean_ctor_get(x_13, 1);
lean_inc(x_18);
lean_inc(x_17);
lean_dec(x_13);
x_19 = lean_nat_add(x_17, x_10);
lean_dec(x_17);
x_20 = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(x_20, 0, x_19);
lean_ctor_set(x_20, 1, x_18);
return x_20;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_strip2Fuel___boxed(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; 
x_3 = lp_beale_x2dcollatz_BealeCollatz_strip2Fuel(x_1, x_2);
lean_dec(x_1);
return x_3;
}
}
LEAN_EXPORT uint8_t lp_beale_x2dcollatz_BealeCollatz_instDecidableEqSieveState_decEq(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; lean_object* x_4; lean_object* x_5; uint8_t x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; uint8_t x_10; uint8_t x_11; 
x_3 = lean_ctor_get(x_1, 0);
x_4 = lean_ctor_get(x_1, 1);
x_5 = lean_ctor_get(x_1, 2);
x_6 = lean_ctor_get_uint8(x_1, sizeof(void*)*3);
x_7 = lean_ctor_get(x_2, 0);
x_8 = lean_ctor_get(x_2, 1);
x_9 = lean_ctor_get(x_2, 2);
x_10 = lean_ctor_get_uint8(x_2, sizeof(void*)*3);
x_11 = lean_nat_dec_eq(x_3, x_7);
if (x_11 == 0)
{
return x_11;
}
else
{
uint8_t x_12; 
x_12 = lean_nat_dec_eq(x_4, x_8);
if (x_12 == 0)
{
return x_12;
}
else
{
uint8_t x_13; 
x_13 = lean_nat_dec_eq(x_5, x_9);
if (x_13 == 0)
{
return x_13;
}
else
{
if (x_6 == 0)
{
if (x_10 == 0)
{
return x_13;
}
else
{
return x_6;
}
}
else
{
return x_10;
}
}
}
}
}
}
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_instDecidableEqSieveState_decEq___boxed(lean_object* x_1, lean_object* x_2) {
_start:
{
uint8_t x_3; lean_object* x_4; 
x_3 = lp_beale_x2dcollatz_BealeCollatz_instDecidableEqSieveState_decEq(x_1, x_2);
lean_dec_ref(x_2);
lean_dec_ref(x_1);
x_4 = lean_box(x_3);
return x_4;
}
}
LEAN_EXPORT uint8_t lp_beale_x2dcollatz_BealeCollatz_instDecidableEqSieveState(lean_object* x_1, lean_object* x_2) {
_start:
{
uint8_t x_3; 
x_3 = lp_beale_x2dcollatz_BealeCollatz_instDecidableEqSieveState_decEq(x_1, x_2);
return x_3;
}
}
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_instDecidableEqSieveState___boxed(lean_object* x_1, lean_object* x_2) {
_start:
{
uint8_t x_3; lean_object* x_4; 
x_3 = lp_beale_x2dcollatz_BealeCollatz_instDecidableEqSieveState(x_1, x_2);
lean_dec_ref(x_2);
lean_dec_ref(x_1);
x_4 = lean_box(x_3);
return x_4;
}
}
static lean_object* _init_lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__0() {
_start:
{
lean_object* x_1; 
x_1 = lean_mk_string_unchecked("{ ", 2, 2);
return x_1;
}
}
static lean_object* _init_lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__1() {
_start:
{
lean_object* x_1; 
x_1 = lean_mk_string_unchecked("rem", 3, 3);
return x_1;
}
}
static lean_object* _init_lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__2() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__1;
x_2 = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(x_2, 0, x_1);
return x_2;
}
}
static lean_object* _init_lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__3() {
_start:
{
lean_object* x_1; lean_object* x_2; lean_object* x_3; 
x_1 = lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__2;
x_2 = lean_box(0);
x_3 = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(x_3, 0, x_2);
lean_ctor_set(x_3, 1, x_1);
return x_3;
}
}
static lean_object* _init_lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__4() {
_start:
{
lean_object* x_1; 
x_1 = lean_mk_string_unchecked(" := ", 4, 4);
return x_1;
}
}
static lean_object* _init_lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__5() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__4;
x_2 = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(x_2, 0, x_1);
return x_2;
}
}
static lean_object* _init_lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__6() {
_start:
{
lean_object* x_1; lean_object* x_2; lean_object* x_3; 
x_1 = lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__5;
x_2 = lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__3;
x_3 = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(x_3, 0, x_2);
lean_ctor_set(x_3, 1, x_1);
return x_3;
}
}
static lean_object* _init_lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__7() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = lean_unsigned_to_nat(7u);
x_2 = lean_nat_to_int(x_1);
return x_2;
}
}
static lean_object* _init_lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__8() {
_start:
{
lean_object* x_1; 
x_1 = lean_mk_string_unchecked(",", 1, 1);
return x_1;
}
}
static lean_object* _init_lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__9() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__8;
x_2 = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(x_2, 0, x_1);
return x_2;
}
}
static lean_object* _init_lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__10() {
_start:
{
lean_object* x_1; 
x_1 = lean_mk_string_unchecked("S", 1, 1);
return x_1;
}
}
static lean_object* _init_lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__11() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__10;
x_2 = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(x_2, 0, x_1);
return x_2;
}
}
static lean_object* _init_lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__12() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = lean_unsigned_to_nat(5u);
x_2 = lean_nat_to_int(x_1);
return x_2;
}
}
static lean_object* _init_lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__13() {
_start:
{
lean_object* x_1; 
x_1 = lean_mk_string_unchecked("C", 1, 1);
return x_1;
}
}
static lean_object* _init_lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__14() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__13;
x_2 = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(x_2, 0, x_1);
return x_2;
}
}
static lean_object* _init_lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__15() {
_start:
{
lean_object* x_1; 
x_1 = lean_mk_string_unchecked("dropped", 7, 7);
return x_1;
}
}
static lean_object* _init_lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__16() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__15;
x_2 = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(x_2, 0, x_1);
return x_2;
}
}
static lean_object* _init_lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__17() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = lean_unsigned_to_nat(11u);
x_2 = lean_nat_to_int(x_1);
return x_2;
}
}
static lean_object* _init_lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__18() {
_start:
{
lean_object* x_1; 
x_1 = lean_mk_string_unchecked(" }", 2, 2);
return x_1;
}
}
static lean_object* _init_lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__19() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__0;
x_2 = lean_string_length(x_1);
return x_2;
}
}
static lean_object* _init_lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__20() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__19;
x_2 = lean_nat_to_int(x_1);
return x_2;
}
}
static lean_object* _init_lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__21() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__0;
x_2 = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(x_2, 0, x_1);
return x_2;
}
}
static lean_object* _init_lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__22() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__18;
x_2 = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(x_2, 0, x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg(lean_object* x_1) {
_start:
{
lean_object* x_2; lean_object* x_3; lean_object* x_4; uint8_t x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; uint8_t x_12; lean_object* x_13; lean_object* x_14; lean_object* x_15; lean_object* x_16; lean_object* x_17; lean_object* x_18; lean_object* x_19; lean_object* x_20; lean_object* x_21; lean_object* x_22; lean_object* x_23; lean_object* x_24; lean_object* x_25; lean_object* x_26; lean_object* x_27; lean_object* x_28; lean_object* x_29; lean_object* x_30; lean_object* x_31; lean_object* x_32; lean_object* x_33; lean_object* x_34; lean_object* x_35; lean_object* x_36; lean_object* x_37; lean_object* x_38; lean_object* x_39; lean_object* x_40; lean_object* x_41; lean_object* x_42; lean_object* x_43; lean_object* x_44; lean_object* x_45; lean_object* x_46; lean_object* x_47; lean_object* x_48; lean_object* x_49; lean_object* x_50; lean_object* x_51; lean_object* x_52; lean_object* x_53; lean_object* x_54; 
x_2 = lean_ctor_get(x_1, 0);
lean_inc(x_2);
x_3 = lean_ctor_get(x_1, 1);
lean_inc(x_3);
x_4 = lean_ctor_get(x_1, 2);
lean_inc(x_4);
x_5 = lean_ctor_get_uint8(x_1, sizeof(void*)*3);
lean_dec_ref(x_1);
x_6 = lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__5;
x_7 = lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__6;
x_8 = lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__7;
x_9 = l_Nat_reprFast(x_2);
x_10 = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(x_10, 0, x_9);
x_11 = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(x_11, 0, x_8);
lean_ctor_set(x_11, 1, x_10);
x_12 = 0;
x_13 = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(x_13, 0, x_11);
lean_ctor_set_uint8(x_13, sizeof(void*)*1, x_12);
x_14 = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(x_14, 0, x_7);
lean_ctor_set(x_14, 1, x_13);
x_15 = lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__9;
x_16 = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(x_16, 0, x_14);
lean_ctor_set(x_16, 1, x_15);
x_17 = lean_box(1);
x_18 = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(x_18, 0, x_16);
lean_ctor_set(x_18, 1, x_17);
x_19 = lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__11;
x_20 = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(x_20, 0, x_18);
lean_ctor_set(x_20, 1, x_19);
x_21 = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(x_21, 0, x_20);
lean_ctor_set(x_21, 1, x_6);
x_22 = lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__12;
x_23 = l_Nat_reprFast(x_3);
x_24 = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(x_24, 0, x_23);
x_25 = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(x_25, 0, x_22);
lean_ctor_set(x_25, 1, x_24);
x_26 = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(x_26, 0, x_25);
lean_ctor_set_uint8(x_26, sizeof(void*)*1, x_12);
x_27 = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(x_27, 0, x_21);
lean_ctor_set(x_27, 1, x_26);
x_28 = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(x_28, 0, x_27);
lean_ctor_set(x_28, 1, x_15);
x_29 = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(x_29, 0, x_28);
lean_ctor_set(x_29, 1, x_17);
x_30 = lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__14;
x_31 = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(x_31, 0, x_29);
lean_ctor_set(x_31, 1, x_30);
x_32 = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(x_32, 0, x_31);
lean_ctor_set(x_32, 1, x_6);
x_33 = l_Nat_reprFast(x_4);
x_34 = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(x_34, 0, x_33);
x_35 = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(x_35, 0, x_22);
lean_ctor_set(x_35, 1, x_34);
x_36 = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(x_36, 0, x_35);
lean_ctor_set_uint8(x_36, sizeof(void*)*1, x_12);
x_37 = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(x_37, 0, x_32);
lean_ctor_set(x_37, 1, x_36);
x_38 = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(x_38, 0, x_37);
lean_ctor_set(x_38, 1, x_15);
x_39 = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(x_39, 0, x_38);
lean_ctor_set(x_39, 1, x_17);
x_40 = lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__16;
x_41 = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(x_41, 0, x_39);
lean_ctor_set(x_41, 1, x_40);
x_42 = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(x_42, 0, x_41);
lean_ctor_set(x_42, 1, x_6);
x_43 = lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__17;
x_44 = l_Bool_repr___redArg(x_5);
x_45 = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(x_45, 0, x_43);
lean_ctor_set(x_45, 1, x_44);
x_46 = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(x_46, 0, x_45);
lean_ctor_set_uint8(x_46, sizeof(void*)*1, x_12);
x_47 = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(x_47, 0, x_42);
lean_ctor_set(x_47, 1, x_46);
x_48 = lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__20;
x_49 = lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__21;
x_50 = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(x_50, 0, x_49);
lean_ctor_set(x_50, 1, x_47);
x_51 = lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__22;
x_52 = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(x_52, 0, x_50);
lean_ctor_set(x_52, 1, x_51);
x_53 = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(x_53, 0, x_48);
lean_ctor_set(x_53, 1, x_52);
x_54 = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(x_54, 0, x_53);
lean_ctor_set_uint8(x_54, sizeof(void*)*1, x_12);
return x_54;
}
}
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; 
x_3 = lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg(x_1);
return x_3;
}
}
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___boxed(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; 
x_3 = lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr(x_1, x_2);
lean_dec(x_2);
return x_3;
}
}
static lean_object* _init_lp_beale_x2dcollatz_BealeCollatz_instReprSieveState___closed__0() {
_start:
{
lean_object* x_1; 
x_1 = lean_alloc_closure((void*)(lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___boxed), 2, 0);
return x_1;
}
}
static lean_object* _init_lp_beale_x2dcollatz_BealeCollatz_instReprSieveState() {
_start:
{
lean_object* x_1; 
x_1 = lp_beale_x2dcollatz_BealeCollatz_instReprSieveState___closed__0;
return x_1;
}
}
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_advanceSieveStep(lean_object* x_1, lean_object* x_2) {
_start:
{
uint8_t x_3; 
x_3 = lean_ctor_get_uint8(x_2, sizeof(void*)*3);
if (x_3 == 0)
{
uint8_t x_4; 
x_4 = !lean_is_exclusive(x_2);
if (x_4 == 0)
{
lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; lean_object* x_13; lean_object* x_14; lean_object* x_15; lean_object* x_16; lean_object* x_17; lean_object* x_18; lean_object* x_19; lean_object* x_20; lean_object* x_21; lean_object* x_22; lean_object* x_23; lean_object* x_24; lean_object* x_25; lean_object* x_26; lean_object* x_27; uint8_t x_28; 
x_5 = lean_ctor_get(x_2, 0);
x_6 = lean_ctor_get(x_2, 1);
x_7 = lean_ctor_get(x_2, 2);
x_8 = lean_unsigned_to_nat(10u);
x_9 = lean_nat_sub(x_8, x_6);
x_10 = lean_unsigned_to_nat(3u);
x_11 = lean_nat_mul(x_10, x_5);
lean_dec(x_5);
x_12 = lean_unsigned_to_nat(1u);
x_13 = lean_nat_add(x_11, x_12);
lean_dec(x_11);
lean_inc(x_13);
x_14 = lp_beale_x2dcollatz_BealeCollatz_strip2Fuel(x_9, x_13);
lean_dec(x_9);
x_15 = lean_ctor_get(x_14, 0);
lean_inc(x_15);
lean_dec_ref(x_14);
x_16 = lean_nat_add(x_6, x_15);
x_17 = lean_nat_mul(x_10, x_7);
lean_dec(x_7);
x_18 = lean_unsigned_to_nat(2u);
x_19 = lean_nat_pow(x_18, x_6);
lean_dec(x_6);
x_20 = lean_nat_add(x_17, x_19);
lean_dec(x_19);
lean_dec(x_17);
x_21 = lean_nat_pow(x_18, x_15);
lean_dec(x_15);
x_22 = lean_nat_div(x_13, x_21);
lean_dec(x_21);
lean_dec(x_13);
x_23 = lean_nat_sub(x_8, x_16);
x_24 = lean_nat_pow(x_18, x_23);
lean_dec(x_23);
x_25 = lean_nat_mod(x_22, x_24);
lean_dec(x_24);
lean_dec(x_22);
x_26 = lean_nat_pow(x_10, x_1);
x_27 = lean_nat_pow(x_18, x_16);
x_28 = lean_nat_dec_lt(x_26, x_27);
if (x_28 == 0)
{
lean_dec(x_27);
lean_dec(x_26);
lean_ctor_set(x_2, 2, x_20);
lean_ctor_set(x_2, 1, x_16);
lean_ctor_set(x_2, 0, x_25);
lean_ctor_set_uint8(x_2, sizeof(void*)*3, x_28);
return x_2;
}
else
{
lean_object* x_29; lean_object* x_30; lean_object* x_31; uint8_t x_32; 
x_29 = lean_nat_sub(x_27, x_26);
lean_dec(x_26);
lean_dec(x_27);
x_30 = lean_unsigned_to_nat(1024u);
x_31 = lean_nat_mul(x_29, x_30);
lean_dec(x_29);
x_32 = lean_nat_dec_lt(x_20, x_31);
lean_dec(x_31);
lean_ctor_set(x_2, 2, x_20);
lean_ctor_set(x_2, 1, x_16);
lean_ctor_set(x_2, 0, x_25);
lean_ctor_set_uint8(x_2, sizeof(void*)*3, x_32);
return x_2;
}
}
else
{
lean_object* x_33; lean_object* x_34; lean_object* x_35; lean_object* x_36; lean_object* x_37; lean_object* x_38; lean_object* x_39; lean_object* x_40; lean_object* x_41; lean_object* x_42; lean_object* x_43; lean_object* x_44; lean_object* x_45; lean_object* x_46; lean_object* x_47; lean_object* x_48; lean_object* x_49; lean_object* x_50; lean_object* x_51; lean_object* x_52; lean_object* x_53; lean_object* x_54; lean_object* x_55; uint8_t x_56; 
x_33 = lean_ctor_get(x_2, 0);
x_34 = lean_ctor_get(x_2, 1);
x_35 = lean_ctor_get(x_2, 2);
lean_inc(x_35);
lean_inc(x_34);
lean_inc(x_33);
lean_dec(x_2);
x_36 = lean_unsigned_to_nat(10u);
x_37 = lean_nat_sub(x_36, x_34);
x_38 = lean_unsigned_to_nat(3u);
x_39 = lean_nat_mul(x_38, x_33);
lean_dec(x_33);
x_40 = lean_unsigned_to_nat(1u);
x_41 = lean_nat_add(x_39, x_40);
lean_dec(x_39);
lean_inc(x_41);
x_42 = lp_beale_x2dcollatz_BealeCollatz_strip2Fuel(x_37, x_41);
lean_dec(x_37);
x_43 = lean_ctor_get(x_42, 0);
lean_inc(x_43);
lean_dec_ref(x_42);
x_44 = lean_nat_add(x_34, x_43);
x_45 = lean_nat_mul(x_38, x_35);
lean_dec(x_35);
x_46 = lean_unsigned_to_nat(2u);
x_47 = lean_nat_pow(x_46, x_34);
lean_dec(x_34);
x_48 = lean_nat_add(x_45, x_47);
lean_dec(x_47);
lean_dec(x_45);
x_49 = lean_nat_pow(x_46, x_43);
lean_dec(x_43);
x_50 = lean_nat_div(x_41, x_49);
lean_dec(x_49);
lean_dec(x_41);
x_51 = lean_nat_sub(x_36, x_44);
x_52 = lean_nat_pow(x_46, x_51);
lean_dec(x_51);
x_53 = lean_nat_mod(x_50, x_52);
lean_dec(x_52);
lean_dec(x_50);
x_54 = lean_nat_pow(x_38, x_1);
x_55 = lean_nat_pow(x_46, x_44);
x_56 = lean_nat_dec_lt(x_54, x_55);
if (x_56 == 0)
{
lean_object* x_57; 
lean_dec(x_55);
lean_dec(x_54);
x_57 = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(x_57, 0, x_53);
lean_ctor_set(x_57, 1, x_44);
lean_ctor_set(x_57, 2, x_48);
lean_ctor_set_uint8(x_57, sizeof(void*)*3, x_56);
return x_57;
}
else
{
lean_object* x_58; lean_object* x_59; lean_object* x_60; uint8_t x_61; lean_object* x_62; 
x_58 = lean_nat_sub(x_55, x_54);
lean_dec(x_54);
lean_dec(x_55);
x_59 = lean_unsigned_to_nat(1024u);
x_60 = lean_nat_mul(x_58, x_59);
lean_dec(x_58);
x_61 = lean_nat_dec_lt(x_48, x_60);
lean_dec(x_60);
x_62 = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(x_62, 0, x_53);
lean_ctor_set(x_62, 1, x_44);
lean_ctor_set(x_62, 2, x_48);
lean_ctor_set_uint8(x_62, sizeof(void*)*3, x_61);
return x_62;
}
}
}
else
{
return x_2;
}
}
}
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_advanceSieveStep___boxed(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; 
x_3 = lp_beale_x2dcollatz_BealeCollatz_advanceSieveStep(x_1, x_2);
lean_dec(x_1);
return x_3;
}
}
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_runMod1024Sieve(lean_object* x_1) {
_start:
{
lean_object* x_2; lean_object* x_3; lean_object* x_4; lean_object* x_5; lean_object* x_6; uint8_t x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; lean_object* x_13; lean_object* x_14; lean_object* x_15; lean_object* x_16; lean_object* x_17; lean_object* x_18; 
x_2 = lean_unsigned_to_nat(2u);
x_3 = lean_nat_mul(x_2, x_1);
x_4 = lean_unsigned_to_nat(1u);
x_5 = lean_nat_add(x_3, x_4);
lean_dec(x_3);
x_6 = lean_unsigned_to_nat(0u);
x_7 = 0;
x_8 = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(x_8, 0, x_5);
lean_ctor_set(x_8, 1, x_6);
lean_ctor_set(x_8, 2, x_6);
lean_ctor_set_uint8(x_8, sizeof(void*)*3, x_7);
x_9 = lp_beale_x2dcollatz_BealeCollatz_advanceSieveStep(x_4, x_8);
x_10 = lp_beale_x2dcollatz_BealeCollatz_advanceSieveStep(x_2, x_9);
x_11 = lean_unsigned_to_nat(3u);
x_12 = lp_beale_x2dcollatz_BealeCollatz_advanceSieveStep(x_11, x_10);
x_13 = lean_unsigned_to_nat(4u);
x_14 = lp_beale_x2dcollatz_BealeCollatz_advanceSieveStep(x_13, x_12);
x_15 = lean_unsigned_to_nat(5u);
x_16 = lp_beale_x2dcollatz_BealeCollatz_advanceSieveStep(x_15, x_14);
x_17 = lean_unsigned_to_nat(6u);
x_18 = lp_beale_x2dcollatz_BealeCollatz_advanceSieveStep(x_17, x_16);
return x_18;
}
}
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_runMod1024Sieve___boxed(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = lp_beale_x2dcollatz_BealeCollatz_runMod1024Sieve(x_1);
lean_dec(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_sieveCollatzIter(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; uint8_t x_4; 
x_3 = lean_unsigned_to_nat(0u);
x_4 = lean_nat_dec_eq(x_1, x_3);
if (x_4 == 1)
{
lean_inc(x_2);
return x_2;
}
else
{
lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; 
x_5 = lean_unsigned_to_nat(1u);
x_6 = lean_nat_sub(x_1, x_5);
x_7 = lp_beale_x2dcollatz_BealeCollatz_sieveCollatzIter(x_6, x_2);
lean_dec(x_6);
x_8 = lp_beale_x2dcollatz_BealeCollatz_collatzStep(x_7);
lean_dec(x_7);
return x_8;
}
}
}
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_sieveCollatzIter___boxed(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; 
x_3 = lp_beale_x2dcollatz_BealeCollatz_sieveCollatzIter(x_1, x_2);
lean_dec(x_2);
lean_dec(x_1);
return x_3;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_beale_x2dcollatz_BealeCollatz_Definitions(uint8_t builtin);
lean_object* initialize_mathlib_Mathlib_Tactic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_beale_x2dcollatz_BealeCollatz_Mod1024Sieve(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_beale_x2dcollatz_BealeCollatz_Definitions(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_mathlib_Mathlib_Tactic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__0 = _init_lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__0();
lean_mark_persistent(lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__0);
lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__1 = _init_lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__1();
lean_mark_persistent(lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__1);
lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__2 = _init_lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__2();
lean_mark_persistent(lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__2);
lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__3 = _init_lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__3();
lean_mark_persistent(lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__3);
lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__4 = _init_lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__4();
lean_mark_persistent(lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__4);
lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__5 = _init_lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__5();
lean_mark_persistent(lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__5);
lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__6 = _init_lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__6();
lean_mark_persistent(lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__6);
lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__7 = _init_lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__7();
lean_mark_persistent(lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__7);
lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__8 = _init_lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__8();
lean_mark_persistent(lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__8);
lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__9 = _init_lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__9();
lean_mark_persistent(lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__9);
lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__10 = _init_lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__10();
lean_mark_persistent(lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__10);
lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__11 = _init_lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__11();
lean_mark_persistent(lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__11);
lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__12 = _init_lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__12();
lean_mark_persistent(lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__12);
lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__13 = _init_lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__13();
lean_mark_persistent(lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__13);
lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__14 = _init_lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__14();
lean_mark_persistent(lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__14);
lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__15 = _init_lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__15();
lean_mark_persistent(lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__15);
lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__16 = _init_lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__16();
lean_mark_persistent(lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__16);
lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__17 = _init_lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__17();
lean_mark_persistent(lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__17);
lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__18 = _init_lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__18();
lean_mark_persistent(lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__18);
lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__19 = _init_lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__19();
lean_mark_persistent(lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__19);
lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__20 = _init_lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__20();
lean_mark_persistent(lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__20);
lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__21 = _init_lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__21();
lean_mark_persistent(lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__21);
lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__22 = _init_lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__22();
lean_mark_persistent(lp_beale_x2dcollatz_BealeCollatz_instReprSieveState_repr___redArg___closed__22);
lp_beale_x2dcollatz_BealeCollatz_instReprSieveState___closed__0 = _init_lp_beale_x2dcollatz_BealeCollatz_instReprSieveState___closed__0();
lean_mark_persistent(lp_beale_x2dcollatz_BealeCollatz_instReprSieveState___closed__0);
lp_beale_x2dcollatz_BealeCollatz_instReprSieveState = _init_lp_beale_x2dcollatz_BealeCollatz_instReprSieveState();
lean_mark_persistent(lp_beale_x2dcollatz_BealeCollatz_instReprSieveState);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
