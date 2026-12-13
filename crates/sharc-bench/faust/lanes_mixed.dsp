// Test source (GPL-3.0-or-later, this repository) for the lane groups of the SIR backend
// (tools/faust-sir/README.md, Lanes): plain Faust, no library functions.
declare name "lanes_mixed";
// No lanes: channels 0 and 1 differ in structure; channels 2 and 3 are the same structure
// but feed each other back.
g = hslider("g", 0.5, 0, 0.9, 0.01);
left = + ~ *(g);
right = + ~ (mem : *(g));
coupled(x, y) = l, r letrec { 'l = x + g * r; 'r = y + g * l; };
process = left, right, coupled;
