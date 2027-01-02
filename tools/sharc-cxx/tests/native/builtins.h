// SPDX-License-Identifier: GPL-3.0-or-later
// What the SHARC does in one instruction, for the reference on this computer.
#pragma once
inline float fclipf(float x, float limit) { return x < -limit ? -limit : x > limit ? limit : x; }
