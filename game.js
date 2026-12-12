'use strict';
const $ = id => document.getElementById(id);
const canvas = $('world');
const gl = canvas.getContext('webgl', { antialias: true, alpha: false });
const ctx = gl ? null : canvas.getContext('2d');
const names = ['Invitation', 'Boarding pass', 'Flight to Paris', 'A walk together', 'Café for two', 'Our portrait', 'Love-lock bridge', 'Under the stars'];
const places = ['PARIS, FRANCE', 'MARRAKECH → PARIS', 'ABOVE THE CLOUDS', 'RUE DES AMOUREUX', 'CAFÉ SOUSOUWA', 'MONTMARTRE', 'PONT DES ARTS', 'TOUR EIFFEL'];
const photos = ['91234', '91231', '80117', '78431', '80141', '80140', '91273', '88909', '82580'];
const keys = new Set();
let chapter = 0, mode = '', score = 0, player = null, partner = null, airplane = null, rings = [], target = null, world = [], camera = [0, 5, 12], look = [0, 2, 0], sky = [.78, .72, .62], fog = 55, time = 0, last = 0, started = 0, progress = 0, photoIndex = 0, chosen = new Set(), sparks = [], stars = [], locked = false, moving = false;
const clamp = (v, a, b) => Math.max(a, Math.min(b, v));
const mix = (a, b, t) => a + (b - a) * t;
const V = (x = 0, y = 0, z = 0) => [x, y, z];
const sub = (a, b) => a.map((v, i) => v - b[i]);
const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
const norm = a => { const l = Math.hypot(...a) || 1; return a.map(v => v / l); };
const dot = (a, b) => a.reduce((s, v, i) => s + v * b[i], 0);
const I = () => [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1];
function mul(a, b) { const r = []; for (let c = 0; c < 4; c++)
    for (let i = 0; i < 4; i++)
        r[c * 4 + i] = a[i] * b[c * 4] + a[4 + i] * b[c * 4 + 1] + a[8 + i] * b[c * 4 + 2] + a[12 + i] * b[c * 4 + 3]; return r; }
function transform(p, r, s) { const [x, y, z] = r, cx = Math.cos(x), sx = Math.sin(x), cy = Math.cos(y), sy = Math.sin(y), cz = Math.cos(z), sz = Math.sin(z); let m = mul([cy, 0, -sy, 0, 0, 1, 0, 0, sy, 0, cy, 0, 0, 0, 0, 1], mul([1, 0, 0, 0, 0, cx, sx, 0, 0, -sx, cx, 0, 0, 0, 0, 1], [cz, sz, 0, 0, -sz, cz, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1])); for (let c = 0; c < 3; c++)
    for (let i = 0; i < 3; i++)
        m[c * 4 + i] *= s[c]; m[12] = p[0]; m[13] = p[1]; m[14] = p[2]; return m; }
function perspective(fov, a, n, f) { const t = 1 / Math.tan(fov / 2); return [t / a, 0, 0, 0, 0, t, 0, 0, 0, 0, (f + n) / (n - f), -1, 0, 0, 2 * f * n / (n - f), 0]; }
function view(eye, at) { const z = norm(sub(eye, at)), x = norm(cross([0, 1, 0], z)), y = cross(z, x); return [x[0], y[0], z[0], 0, x[1], y[1], z[1], 0, x[2], y[2], z[2], 0, -dot(x, eye), -dot(y, eye), -dot(z, eye), 1]; }
function rgb(h) { if (Array.isArray(h))
    return h; return [parseInt(h.slice(1, 3), 16) / 255, parseInt(h.slice(3, 5), 16) / 255, parseInt(h.slice(5, 7), 16) / 255]; }
let program, loc = {}, meshes = {};
function shader(type, source) { const s = gl.createShader(type); gl.shaderSource(s, source); gl.compileShader(s); if (!gl.getShaderParameter(s, gl.COMPILE_STATUS))
    throw Error(gl.getShaderInfoLog(s)); return s; }
function mesh(vertices) { if (!gl) return {vertices}; const buffer = gl.createBuffer(); gl.bindBuffer(gl.ARRAY_BUFFER, buffer); gl.bufferData(gl.ARRAY_BUFFER, new Float32Array(vertices), gl.STATIC_DRAW); return { buffer, n: vertices.length / 6 }; }
function triangle(out, a, b, c) { const n = norm(cross(sub(b, a), sub(c, a))); for (const p of [a, b, c])
    out.push(...p, ...n); }
function quad(out, a, b, c, d) { triangle(out, a, b, c); triangle(out, a, c, d); }
function createMeshes() {
    let v = [];
    const a = [[-.5, -.5, -.5], [.5, -.5, -.5], [.5, .5, -.5], [-.5, .5, -.5], [-.5, -.5, .5], [.5, -.5, .5], [.5, .5, .5], [-.5, .5, .5]];
    for (const f of [[0, 3, 2, 1], [4, 5, 6, 7], [0, 4, 7, 3], [1, 2, 6, 5], [3, 7, 6, 2], [0, 1, 5, 4]])
        quad(v, ...f.map(i => a[i]));
    meshes.box = mesh(v);
    for (const [name, top, bottom] of [['cylinder', 1, 1], ['cone', 0, 1], ['taper', .72, 1]]) {
        v = [];
        for (let i = 0; i < (gl?16:8); i++) {
            const a = i * Math.PI / (gl?8:4), b = (i + 1) * Math.PI / (gl?8:4), A = [Math.cos(a), -.5, Math.sin(a)], B = [Math.cos(b), -.5, Math.sin(b)], C = [Math.cos(b) * top, .5, Math.sin(b) * top], D = [Math.cos(a) * top, .5, Math.sin(a) * top];
            quad(v, A, D, C, B);
            triangle(v, [0, -.5, 0], A, B);
            if (top)
                triangle(v, [0, .5, 0], C, D);
        }
        meshes[name] = mesh(v);
    }
    v = [];
    const sp = (a, b) => [Math.sin(a) * Math.cos(b), Math.cos(a), Math.sin(a) * Math.sin(b)];
    for (let i = 0; i < (gl?10:5); i++)
        for (let j = 0; j < (gl?16:8); j++) {
            let a = i * Math.PI / (gl?10:5), b = (i + 1) * Math.PI / (gl?10:5), c = j * Math.PI / (gl?8:4), d = (j + 1) * Math.PI / (gl?8:4);
            quad(v, sp(a, c), sp(a, d), sp(b, d), sp(b, c));
        }
    meshes.sphere = mesh(v);
    v = [];
    const tor = (a, b) => [(1 + .11 * Math.cos(b)) * Math.cos(a), (1 + .11 * Math.cos(b)) * Math.sin(a), .11 * Math.sin(b)];
    for (let i = 0; i < (gl?32:16); i++)
        for (let j = 0; j < (gl?8:4); j++) {
            let a = i * Math.PI / (gl?16:8), b = (i + 1) * Math.PI / (gl?16:8), c = j * Math.PI / (gl?4:2), d = (j + 1) * Math.PI / (gl?4:2);
            quad(v, tor(a, c), tor(b, c), tor(b, d), tor(a, d));
        }
    meshes.ring = mesh(v);
}
function init() { if (!gl) { if (!ctx) throw Error('No graphics context'); createMeshes(); return; } program = gl.createProgram(); gl.attachShader(program, shader(gl.VERTEX_SHADER, `attribute vec3 aPos,aNorm; uniform mat4 uModel,uVP; uniform vec3 uEye; varying vec3 n; varying float dist; void main(){vec4 p=uModel*vec4(aPos,1.); n=normalize(mat3(uModel)*aNorm); dist=distance(p.xyz,uEye); gl_Position=uVP*p;}`)); gl.attachShader(program, shader(gl.FRAGMENT_SHADER, `precision mediump float; uniform vec3 uColor,uSky; uniform float uFog,uGlow; varying vec3 n; varying float dist; void main(){float l=.58+.42*max(dot(normalize(n),normalize(vec3(-.5,.9,.65))),0.); vec3 c=uColor*mix(l,1.,uGlow); float f=smoothstep(uFog*.3,uFog,dist); gl_FragColor=vec4(mix(c,uSky,f),1.);}`)); gl.linkProgram(program); if (!gl.getProgramParameter(program, gl.LINK_STATUS))
    throw Error(gl.getProgramInfoLog(program)); gl.useProgram(program); for (const k of ['uModel', 'uVP', 'uColor', 'uSky', 'uFog', 'uGlow', 'uEye'])
    loc[k] = gl.getUniformLocation(program, k); loc.aPos = gl.getAttribLocation(program, 'aPos'); loc.aNorm = gl.getAttribLocation(program, 'aNorm'); gl.enableVertexAttribArray(loc.aPos); gl.enableVertexAttribArray(loc.aNorm); gl.enable(gl.DEPTH_TEST); createMeshes(); }
function group(p = V(), parent = world) { const g = { p, r: V(), s: [1, 1, 1], children: [], visible: true }; parent.push(g); return g; }
function obj(type, p, s, c, parent = world, r = V(), glow = 0) { const o = { type, p, s, c: rgb(c), r, glow, visible: true }; parent.push(o); return o; }
const box = (p, s, c, g, r) => obj('box', p, s, c, g, r);
const ball = (p, s, c, g, r, glow) => obj('sphere', p, s, c, g, r, glow);
const cyl = (p, s, c, g, r) => obj('cylinder', p, s, c, g, r);
const ring = (p, s, c, g, r, glow) => obj('ring', p, s, c, g, r, glow);
function beam(a, b, w, c, g = world) { const d = sub(b, a), l = Math.hypot(...d), p = a.map((v, i) => (v + b[i]) / 2); const yaw = Math.atan2(d[0], d[2]), pitch = Math.acos(clamp(d[1] / l, -1, 1)); return box(p, [w, l, w], c, g, [pitch, yaw, 0]); }
function render() { if (!gl) { renderSoftware(); return; } const w = Math.max(1, Math.floor(canvas.clientWidth * Math.min(devicePixelRatio, 1.5))), h = Math.max(1, Math.floor(canvas.clientHeight * Math.min(devicePixelRatio, 1.5))); if (canvas.width !== w || canvas.height !== h) {
    canvas.width = w;
    canvas.height = h;
} gl.viewport(0, 0, w, h); gl.clearColor(...sky, 1); gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT); gl.uniformMatrix4fv(loc.uVP, false, mul(perspective(Math.PI / 3, w / h, .1, 160), view(camera, look))); gl.uniform3fv(loc.uSky, sky); gl.uniform3fv(loc.uEye, camera); gl.uniform1f(loc.uFog, fog); let bound = null; function draw(items, mat) { for (const o of items) {
    if (!o.visible)
        continue;
    const m = mul(mat, transform(o.p, o.r, o.s));
    if (o.children) {
        draw(o.children, m);
        continue;
    }
    const geo = meshes[o.type];
    if (bound !== geo) {
        gl.bindBuffer(gl.ARRAY_BUFFER, geo.buffer);
        gl.vertexAttribPointer(loc.aPos, 3, gl.FLOAT, false, 24, 0);
        gl.vertexAttribPointer(loc.aNorm, 3, gl.FLOAT, false, 24, 12);
        bound = geo;
    }
    gl.uniformMatrix4fv(loc.uModel, false, m);
    gl.uniform3fv(loc.uColor, o.c);
    gl.uniform1f(loc.uGlow, o.glow);
    gl.drawArrays(gl.TRIANGLES, 0, geo.n);
} } draw(world, I()); }
// Software 3D fallback: project the same meshes when WebGL is disabled.
function renderSoftware() {
    const w=Math.max(1,Math.floor(canvas.clientWidth)),h=Math.max(1,Math.floor(canvas.clientHeight));
    if(canvas.width!==w||canvas.height!==h){canvas.width=w;canvas.height=h;}
    const color=c=>`rgb(${c.map(v=>Math.round(clamp(v,0,1)*255)).join(',')})`;
    ctx.fillStyle=color(sky);ctx.fillRect(0,0,w,h);
    const vm=view(camera,look), focal=h*.866, tris=[], light=norm([-.5,.9,.65]);
    function point(m,x,y,z){return [m[0]*x+m[4]*y+m[8]*z+m[12],m[1]*x+m[5]*y+m[9]*z+m[13],m[2]*x+m[6]*y+m[10]*z+m[14]];}
    function clip(poly){const out=[];for(let i=0;i<poly.length;i++){const a=poly[i],b=poly[(i+1)%poly.length],ia=a[2]<-.2,ib=b[2]<-.2;if(ia)out.push(a);if(ia!==ib){const t=(-.2-a[2])/(b[2]-a[2]);out.push([mix(a[0],b[0],t),mix(a[1],b[1],t),-.2]);}}return out;}
    function draw(items,parent){for(const o of items){if(!o.visible)continue;const m=mul(parent,transform(o.p,o.r,o.s));if(o.children){draw(o.children,m);continue;}const mv=mul(vm,m),v=meshes[o.type].vertices;const ground=(o.s[0]>20||o.s[2]>20)&&o.s[1]<.5;for(let k=0;k<v.length;k+=18){const a=point(mv,v[k],v[k+1],v[k+2]),b=point(mv,v[k+6],v[k+7],v[k+8]),c=point(mv,v[k+12],v[k+13],v[k+14]);const n=cross(sub(b,a),sub(c,a));if(dot(n,a)>=0)continue;const poly=clip([a,b,c]);if(poly.length<3)continue;const ps=poly.map(q=>[w/2+q[0]*focal/-q[2],h/2-q[1]*focal/-q[2]]);if(ps.every(q=>q[0]<0)||ps.every(q=>q[0]>w)||ps.every(q=>q[1]<0)||ps.every(q=>q[1]>h))continue;const z=-(a[2]+b[2]+c[2])/3, nx=v[k+3],ny=v[k+4],nz=v[k+5];const nn=norm([m[0]*nx+m[4]*ny+m[8]*nz,m[1]*nx+m[5]*ny+m[9]*nz,m[2]*nx+m[6]*ny+m[10]*nz]);const shade=mix(.58+.42*Math.max(0,dot(nn,light)),1,o.glow);let f=clamp((z-fog*.3)/(fog*.7),0,1);f=f*f*(3-2*f);tris.push({ps,z:ground?1000-o.p[1]*10:z,c:color(o.c.map((q,i)=>mix(q*shade,sky[i],f)))});}}}
    draw(world,I());tris.sort((a,b)=>b.z-a.z);for(const t of tris){ctx.beginPath();ctx.moveTo(...t.ps[0]);for(let j=1;j<t.ps.length;j++)ctx.lineTo(...t.ps[j]);ctx.closePath();ctx.fillStyle=t.c;ctx.fill();}
}
function rose(x, y, z, g = world) { cyl([x, y + .18, z], [.018, .4, .018], '#3a6648', g); ball([x + .075, y + .18, z], [.10, .035, .045], '#54885a', g, [0, 0, .5]); for (let i = 0; i < 5; i++) {
    const a = i * 1.257;
    ball([x + Math.cos(a) * .067, y + .40, z + Math.sin(a) * .067], [.085, .085, .08], '#ae3845', g);
} ball([x, y + .43, z], [.06, .07, .06], '#e25a58', g); }
function tree(x, z) { cyl([x, .8, z], [.16, 1.6, .16], '#745242'); for (let i = 0; i < 5; i++) {
    let a = i * 2.4;
    ball([x + Math.sin(a) * .45, 2.0 + (i % 2) * .6, z + Math.cos(a) * .45], [.75, .95, .75], i % 2 ? '#76935a' : '#426b48');
} }
function lamp(x, z) { cyl([x, 1.7, z], [.065, 3.4, .065], '#283b3a'); cyl([x, .14, z], [.22, .28, .22], '#283b3a'); box([x, 3.4, z], [.35, .55, .35], '#ffe0a0', world, V()).glow = 1; obj('cone', [x, 3.77, z], [.28, .25, .28], '#34403c'); }
function character(x, z, isSalma = false) { const g = group([x, 0, z]); const a = g.children; const skin = isSalma ? '#c98e68' : '#ba805d', hair = isSalma ? '#50352b' : '#302926', shirt = isSalma ? '#42634d' : '#eee0c3', pants = isSalma ? '#7695aa' : '#514b42'; const legs = []; for (let side of [-1, 1]) {
    const l = group([side * .16, .87, 0], a);
    legs.push(l);
    box([0, -.32, 0], [.25, .67, .27], pants, l.children);
    ball([0, -.68, .075], [.16, .10, .24], '#f1e6d6', l.children);
} obj('taper', [0, 1.18, 0], [.34, .68, .22], shirt, a); box([0, .88, 0], [.62, .14, .40], pants, a); if (!isSalma) {
    box([0, 1.42, .21], [.1, .20, .025], '#8d7556', a);
    for (const k of [-1, 1])
        box([k * .09, 1.47, .225], [.13, .11, .04], '#f8eedc', a, [0, 0, k * .4]);
} const arms = []; for (const side of [-1, 1]) {
    const arm = group([side * .36, 1.40, 0], a);
    arm.r[2] = side * .12;
    arms.push(arm);
    box([0, -.20, 0], [.19, .42, .21], shirt, arm.children);
    ball([0, -.46, 0], [.10, .13, .11], skin, arm.children);
} cyl([0, 1.56, 0], [.11, .22, .11], skin, a); ball([0, 1.90, 0], [.31, .34, .29], skin, a); ball([0, 2.08, -.025], [.33, .20, .30], hair, a); if (isSalma) {
    for (const k of [-1, 1]) {
        ball([k * .27, 1.78, -.07], [.115, .50, .17], hair, a, [0, 0, k * .16]);
        ball([k * .15, 1.51, -.18], [.19, .53, .16], hair, a);
    }
}
else {
    for (let k = 0; k < 4; k++)
        ball([-.21 + k * .12, 2.11, .075], [.13, .12, .21], hair, a, [0, 0, -.35]);
} for (const k of [-1, 1]) {
    ring([k * .135, 1.94, .275], [.115, .086, .6], '#292728', a);
    ball([k * .13, 1.94, .28], [.027, .032, .016], '#3a2925', a);
} box([0, 1.95, .29], [.06, .025, .02], '#292728', a); ball([0, 1.86, .28], [.05, .058, .055], skin, a); box([0, 1.79, .268], [.105, .022, .018], '#834941', a); g.legs = legs; g.arms = arms; return g; }
function tower(x, z, scale = 1, lit = false) { const g = group([x, 0, z]); g.s = [scale, scale, scale]; const c = lit ? '#b89962' : '#806348'; let levels = [[0, 3], [3, 2.1], [5.8, 1.25], [9.6, .55], [13.1, .28], [15, .10]]; for (let j = 0; j < levels.length - 1; j++) {
    const [y, a] = levels[j], [yy, b] = levels[j + 1];
    for (let sx of [-1, 1])
        for (let sz of [-1, 1])
            beam([sx * a, y, sz * a], [sx * b, yy, sz * b], .20, c, g.children);
    for (let k of [-1, 1]) {
        beam([-a, y, k * a], [b, yy, k * b], .09, c, g.children);
        beam([a, y, k * a], [-b, yy, k * b], .09, c, g.children);
        beam([k * a, y, -a], [k * b, yy, b], .09, c, g.children);
        beam([k * a, y, a], [k * b, yy, -b], .09, c, g.children);
    }
    if (j > 0)
        box([0, y, 0], [a * 2.3, .23, a * 2.3], c, g.children);
} cyl([0, 15.6, 0], [.055, 1.3, .055], c, g.children); if (lit) {
    for (let j = 1; j < 15; j++) {
        let a = mix(2.8, .2, j / 15);
        for (const s of [-1, 1])
            ball([s * a, j, a], [.09, .09, .09], '#ffe9a0', g.children, V(), 1);
    }
} }
function building(x, z, h, color) { const front = x < 0 ? 1 : -1; box([x, h / 2, z], [3.5, h, 5.8], color); box([x, h + .15, z], [3.85, .3, 6.1], '#a8947d'); box([x, h + .65, z], [3.5, .9, 5.8], '#636e70'); for (let y = 1.5; y < h - .4; y += 1.8)
    for (let k = -2; k <= 2; k += 2) {
        const xx = x + front * 1.77;
        box([xx, y, z + k], [.065, 1.05, .75], '#f2dfbe');
        box([xx + front * .05, y, z + k], [.08, .86, .58], '#3e5155');
        box([xx + front * .10, y - .58, z + k], [.30, .1, .94], '#b7a48a');
    } box([x + front * 1.8, .4, z], [.08, .8, 5.7], '#9a8878'); }
function road() { box([0, -.14, -9], [32, .24, 70], '#bcb39a'); box([0, -.01, -9], [5.7, .08, 70], '#9d9387'); for (let z = 10; z > -40; z -= 1.15)
    for (let x = -2.4; x < 3; x += 1.2)
        box([x + ((Math.round(z) % 2) * .14), .038, z], [1.08, .035, 1.01], (Math.round(z + x) % 2) ? '#b2a596' : '#a79b8c'); for (let k = 0; k < 7; k++) {
    const z = 5 - k * 6.3;
    building(-6.7, z, 5.4 + (k % 3) * .8, ['#e8d1ae', '#d4b9a2', '#e2c9a4'][k % 3]);
    building(6.7, z, 5.7 + (k % 2) * 1.2, ['#d7bc9f', '#ead6ba', '#ceb4a2'][k % 3]);
    if (k % 2 === 0) {
        lamp(-3.55, z);
        lamp(3.55, z - 3);
        tree(-4, z - 2);
        tree(4, z + 1);
    }
} tower(0, -34, 1.15); }
function cafeTable(x, z) { cyl([x, .87, z], [.82, .12, .82], '#f0e5cb'); cyl([x, .43, z], [.09, .86, .09], '#40514a'); cyl([x, .08, z], [.4, .12, .4], '#40514a'); for (const side of [-1, 1]) {
    box([x + side * 1.05, .48, z], [.56, .12, .56], '#ad8257');
    box([x + side * 1.30, .84, z], [.10, .67, .57], '#ad8257');
    for (const dx of [-.2, .2])
        for (const dz of [-.2, .2])
            box([x + side * 1.05 + dx, .22, z + dz], [.06, .46, .06], '#45433b');
} cyl([x, .99, z], [.15, .23, .15], '#fbf3e3'); rose(x, 1.08, z); cyl([x - .42, .96, z + .20], [.25, .05, .25], '#f8efdd'); for (let i = 0; i < 3; i++)
    ball([x - .52 + i * .10, 1.03, z + .2], [.09, .08, .10], '#e24f56'); cyl([x + .42, .96, z + .16], [.26, .05, .26], '#f8efdd'); for (let i = 0; i < 2; i++) {
    ball([x + .37 + i * .15, 1.035, z + .16], [.12, .065, .18], '#d9aa64');
    ball([x + .37 + i * .15, 1.08, z + .16], [.10, .045, .14], '#69934e');
} cyl([x + .42, 1.09, z - .32], [.105, .36, .105], '#edbd42'); box([x + .42, 1.1, z - .21], [.15, .12, .02], '#4e8559'); }
function park(night = false) { box([0, -.15, 0], [70, .25, 80], night ? '#33463b' : '#8fa67a'); box([0, .01, 1], [5, .06, 55], night ? '#82715f' : '#d8c5a4'); for (let i = 0; i < 9; i++) {
    tree(-7, -i * 5 + 10);
    tree(7, -i * 5 + 10);
    if (i % 2 === 0) {
        lamp(-3.5, -i * 5 + 6);
        lamp(3.5, -i * 5 + 6);
    }
} tower(0, -15, 1.35, night); for (let i = 0; i < 12; i++)
    rose(-3 + (i % 2) * 6, .05, 3 - i * .85); }
function plane() { const g = group([0, 3, 0]); const a = g.children; ball([0, 0, 0], [.38, .43, 1.75], '#f5e6cd', a); ball([0, .12, -1.43], [.25, .24, .48], '#38505c', a); box([0, -.1, .05], [3.6, .10, .64], '#f3e8d6', a, [0, .12, 0]); box([0, .12, 1.35], [1.6, .09, .35], '#f3e8d6', a); box([0, .48, 1.37], [.10, .85, .56], '#a53e45', a, [.22, 0, 0]); for (const side of [-1, 1]) {
    ball([side * 1.05, -.24, .05], [.22, .23, .55], '#e9dac6', a);
    ball([side * 1.05, -.24, -.43], [.145, .145, .12], '#39474a', a);
    for (let i = 0; i < 5; i++)
        box([side * .34, .12, -.7 + i * .27], [.04, .12, .12], '#47616c', a);
} return g; }
function setChapter(i) {
    chapter = i;
    mode = '';
    world = [];
    player = null;
    partner = null;
    airplane = null;
    target = null;
    score = 0;
    progress = 0;
    rings = [];
    sparks = [];
    stars = [];
    moving = false;
    keys.clear();
    document.body.dataset.chapter=String(i); $('chapter').textContent = `CHAPTER ${String(i + 1).padStart(2, '0')} / 08`;
    $('place').textContent = places[i];
    $('dots').innerHTML = names.map((_, j) => `<i class="${j === i ? 'on' : ''}" title="${names[j]}"></i>`).join('');
    $('hud').hidden = true;
    $('pad').hidden = true;
    $('skip').hidden = true;
    $('marker').hidden = true;
    $('toast').textContent = '';
    $('hint').textContent = 'A little adventure, made just for you.';
    sky = rgb('#dfbfa7');
    fog = 65;
    switch (i) {
        case 0:
            park();
            player = character(-.65, 1);
            partner = character(.65, 1, true);
            camera = [5.7, 4.2, 13.5];
            look = [0, 6, -7];
            dialog('A letter for you', 'Sousouwa dyali', '<div class="envelope"><span class="seal">♥</span></div><p>There is a little adventure waiting for you, my sweetheart.</p>', [['Open my letter', () => setChapter(1)]]);
            break;
        case 1:
            park();
            player = character(-.65, 1);
            partner = character(.65, 1, true);
            camera = [4.5, 3.4, 8.5];
            look = [0, 3, -3];
            dialog('You are invited', 'A date in Paris?', '<p>One ticket for Salma. One ticket for Anas.<br>Destination: wherever we are together.</p><div class="ticket">RAK <span>✈</span> CDG<br><small>PASSENGERS · ANAS & SALMA</small></div>', [['Yes, let’s go!', () => setChapter(2)], ['Read the invitation again', () => setChapter(0)]]);
            break;
        case 2:
            sky = rgb('#a4c3d3');
            fog = 75;
            box([0, -2, -24], [120, .4, 140], '#9bb482');
            for (let i = 0; i < 26; i++) {
                let x = Math.sin(i * 83) * 30, z = 5 - i * 2.4;
                for (let j = 0; j < 4; j++)
                    ball([x + j * .65, 7 + Math.cos(i) * 2, z], [1.4, .55, .75], '#f7e9da');
            }
            airplane = plane();
            camera = [0, 5.5, 9.5];
            look = [0, 3, -9];
            for (let i = 0; i < 5; i++) {
                let x = [0, 2, -2, 1.2, 0][i], y = [3, 4.2, 2.6, 4, 3][i];
                rings.push(ring([x, y, -12 - i * 12], [1.25, 1.25, 1.25], '#f8d078', world, V(), 1));
            }
            dialog('Flight AS 1603', 'Fly to Paris', '<p>Steer through five golden rings. Use arrow keys, WASD or the on-screen controls.</p>', [['Take off', () => activity('flight')]]);
            break;
        case 3:
            road();
            player = character(-.35, 5);
            partner = character(.7, 5, true);
            for (let i = 0; i < 7; i++)
                rose(-1.7 + (i % 3) * .12, .1, -8 - i * .2);
            target = group([0, 0, -9]);
            ring([0, .06, 0], [1.05, 1.05, .4], '#f6d17f', target.children, [-Math.PI / 2, 0, 0], 1);
            camera = [4, 4.3, 11];
            look = [0, 1, -4];
            dialog('Bonjour, Paris', 'Take my hand', '<p>Walk together to the golden circle near the red flowers.</p>', [['Let’s walk', () => activity('walk')]]);
            break;
        case 4:
            road();
            cafeTable(0, 0);
            player = character(-1.5, .5);
            partner = character(1.5, .5, true);
            player.r[1] = .6;
            partner.r[1] = -.6;
            camera = [4, 3.8, 6];
            look = [0, 1.25, 0];
            chosen = new Set();
            menu();
            break;
        case 5:
            road();
            player = character(-1.5, 1.0);
            partner = character(1.5, 1.0, true);
            for (let x of [-.85, .85])
                beam([x, 0, -.6], [x * .6, 3, -1.1], .09, '#93623d');
            beam([0, 0, -2], [0, 3, -1], .09, '#93623d');
            box([0, 1.75, -.95], [1.75, 1.65, .1], '#b38950');
            box([0, 1.75, -.88], [1.55, 1.45, .07], '#f4dfb7');
            camera = [4, 3.8, 7];
            look = [0, 1.7, -.5];
            photoIndex = 0;
            dialog('A keepsake from Paris', 'Our little portrait', '<p>Every photo is a little piece of our story.</p>', [['Reveal our portrait', gallery]]);
            break;
        case 6:
            sky = rgb('#bda1ac');
            box([0, -.8, 0], [65, .2, 70], '#72909a');
            box([0, .05, 0], [5, .35, 30], '#a78c75');
            for (let side of [-1, 1])
                for (let z = -13; z < 14; z += 1.5) {
                    const x = side * 2.4;
                    box([x, .95, z], [.085, 1.6, .085], '#354549');
                    beam([x, .32, z], [x, 1.58, z + 1.5], .045, '#354549');
                    beam([x, 1.58, z], [x, .32, z + 1.5], .045, '#354549');
                    if (z % 3 < 1) {
                        box([x - .05 * side, .95, z + .3], [.18, .23, .18], z % 2 ? '#ad4746' : '#d8b365');
                        ring([x, .13 + .95, z + .3], [.11, .12, .6], '#b6a077', world, [0, Math.PI / 2, 0]);
                    }
                }
            for (let s of [-1, 1])
                box([s * 2.4, 1.63, 0], [.12, .12, 30], '#354549');
            tower(9, -17, 1.2, true);
            player = character(-.65, 1);
            partner = character(.55, 1, true);
            camera = [4.3, 3.3, 8];
            look = [0, 1.4, -2];
            locked = false;
            dialog('Pont des Arts', 'Lock our love', '<p>One little lock, two hearts, and a promise to keep choosing each other.</p>', [['Attach our love lock', attachLock]]);
            break;
        case 7:
            sky = rgb('#33364f');
            fog = 85;
            park(true);
            player = character(-.65, 1);
            partner = character(.65, 1, true);
            camera = [4.8, 4.5, 11];
            look = [0, 6, -7];
            for (let i = 0; i < 65; i++) {
                const x = Math.sin(i * 19.7) * 40, y = 8 + (i * 7 % 19), z = -20 - (i % 7) * 4;
                stars.push(ball([x, y, z], [.035, .035, .035], '#ffefbd', world, V(), 1));
            }
            dialog('16 March 2025 · our beginning', 'My sweetheart', '<p>I’ll love u babe today and tomorrow and everday my sweetheart ❤️</p><p class="count" id="days"></p>', [['One last question…', question]]);
            updateDays();
            break;
    }
}
function dialog(kicker, title, body, buttons) { const el = $('dialog'); el.innerHTML = `<section class="paper ${chapter < 2 ? 'hero' : ''}"><div class="eyebrow">${kicker}</div><h1>${title}</h1>${body}<div class="actions"></div></section>`; const row = el.querySelector('.actions'); buttons.forEach(([label, fn], i) => { const b = document.createElement('button'); b.className = i ? 'secondary' : 'primary'; b.textContent = label; b.onclick = fn; row.append(b); }); }
function activity(type) { mode = type; $('dialog').innerHTML = ''; $('hud').hidden = false; $('pad').hidden = false; $('skip').hidden = false; started = time; $('hint').textContent = 'WASD / arrows · hold to move'; if (type === 'flight') {
    $('hud').textContent = 'Golden rings · 0 / 5';
}
else {
    $('hud').textContent = 'Walk to the golden circle ♥';
    $('marker').hidden = false;
} }
function menu() { dialog('A table for two', 'Your favorites', '<p>Tap each treat to order our little Paris feast.</p><div class="menu">' + [['taco', '🌮', 'Tacosssss'], ['berry', '🍓', 'Fraise'], ['drink', '🍹', 'Hawai']].map(([id, e, t]) => `<button data-food="${id}" aria-pressed="${chosen.has(id)}"><strong>${e}</strong>${t}</button>`).join('') + '</div><p>' + (chosen.size === 3 ? 'Everything you love, at one table. ♥' : `${chosen.size} of 3 ordered`) + '</p>', chosen.size === 3 ? [['Open the hidden note', () => dialog('From Anas, with love', 'That special night', '<p>One of my favorite memories is the night we spent together. I wish I could hold on to that feeling forever.</p>', [['Let’s make a portrait', () => setChapter(5)]])]] : []); document.querySelectorAll('[data-food]').forEach(b => b.onclick = () => { chosen.add(b.dataset.food); menu(); }); }
function gallery() { dialog('Our real memories', photoIndex === 0 ? 'My favorite place is you' : 'A moment to keep', `<img class="photo" src="assets/${photos[photoIndex]}.jpg" alt="A photo from Anas and Salma’s memories"><div class="photo-controls"><button id="prevPhoto" aria-label="Previous photo">‹</button><span>${photoIndex + 1} / ${photos.length}</span><button id="nextPhoto" aria-label="Next photo">›</button></div>`, [['Keep this memory', () => setChapter(6)]]); $('prevPhoto').onclick = () => { photoIndex = (photoIndex + photos.length - 1) % photos.length; gallery(); }; $('nextPhoto').onclick = () => { photoIndex = (photoIndex + 1) % photos.length; gallery(); }; }
function attachLock() { if (locked)
    return; locked = true; const g = group([2.23, 1.25, 1]); box([0, 0, 0], [.28, .33, .22], '#bd3f4b', g.children); ring([0, .20, 0], [.11, .17, .65], '#f4ce77', g.children, V(), 1); dialog('A promise in Paris', 'A + S, forever', '<p>Our little red lock is on the bridge. Wherever life takes us, I hope we always find our way back to each other.</p>', [['To the Eiffel Tower', () => setChapter(7)]]); }
function updateDays() { const e = $('days'); if (e) {
    const n = Math.max(0, Math.floor((Date.now() - new Date('2025-03-16T00:00:00').getTime()) / 86400000));
    e.textContent = `${n.toLocaleString('en-US')} days of us, and counting ♡`;
} }
function question() { dialog('One last thing', 'Will you love me forever?', '<p>For today, tomorrow, and all the little moments in between.</p>', [['Yes, my love ♥', celebrate], ['I need a moment', () => dialog('No rush, sweetheart', 'You mean the world to me', '<p>Take all the time you need. This little world will be here for you.</p>', [['Back to the question', question], ['Start over', () => setChapter(0)]])]]); }
function celebrate() { mode = 'fireworks'; dialog('Anas & Salma', 'Forever starts with us', '<img class="photo" src="assets/91234.jpg" alt="Anas and Salma together"><p>I love you, sousouwa dyali. ❤️</p>', [['Replay our date', () => setChapter(0)]]); for (let i = 0; i < 5; i++)
    burst(Math.sin(i * 4) * 7, 9 + i % 3 * 2, -13 - i % 2 * 4); }
function burst(x, y, z) { const colors = ['#ffd68c', '#f8a8b7', '#b7e3af', '#fff1d2']; for (let i = 0; i < 25; i++) {
    const a = i * 2.399, v = [Math.cos(a) * 2.7, Math.sin(a) * 2.7, Math.sin(i * 4) * 1.5], o = ball([x, y, z], [.055, .055, .055], colors[i % 4], world, V(), 1);
    sparks.push({ o, v, age: 0 });
} }
function step(dt) {
    const dx = (keys.has('right') ? 1 : 0) - (keys.has('left') ? 1 : 0), dy = (keys.has('up') ? 1 : 0) - (keys.has('down') ? 1 : 0);
    if (mode === 'flight') {
        airplane.p[0] = clamp(airplane.p[0] + dx * dt * 3.8, -4.3, 4.3);
        airplane.p[1] = clamp(airplane.p[1] + dy * dt * 3.2, 1, 6);
        airplane.p[2] -= dt * 7;
        airplane.r[2] = mix(airplane.r[2], -dx * .35, .13);
        camera = [airplane.p[0] * .35, airplane.p[1] + 2.6, airplane.p[2] + 9];
        look = [airplane.p[0] * .55, airplane.p[1], airplane.p[2] - 9];
        for (const r of rings) {
            if (r.visible && airplane.p[2] <= r.p[2] + .2) {
                if (Math.hypot(airplane.p[0] - r.p[0], airplane.p[1] - r.p[1]) < 1.35) {
                    r.visible = false;
                    score++;
                    $('toast').textContent = 'Perfect! ♥';
                }
                else {
                    r.visible = false;
                    $('toast').textContent = 'Keep flying, sweetheart!';
                }
                progress++;
                $('hud').textContent = `Golden rings · ${score} / 5`;
            }
        }
        if (progress === rings.length) {
            mode = '';
            $('pad').hidden = true;
            $('skip').hidden = true;
            $('hud').hidden = true;
            $('toast').textContent = '';
            dialog('Welcome to France', 'We made it!', `<p>You collected ${score} of 5 golden rings. Paris is waiting for us.</p>`, [['Explore Paris', () => setChapter(3)], ['Try the flight again', () => setChapter(2)]]);
        }
    }
    if (mode === 'walk') {
        moving = !!(dx || dy);
        player.p[0] = clamp(player.p[0] + dx * dt * 2.6, -2.2, 1.2);
        player.p[2] = clamp(player.p[2] - dy * dt * 3.2, -12, 7);
        if (moving) {
            player.r[1] = Math.atan2(dx, -dy);
            partner.r[1] = player.r[1];
        }
        partner.p[0] = mix(partner.p[0], player.p[0] + .85, Math.min(1, dt * 8));
        partner.p[2] = mix(partner.p[2], player.p[2] + .1, Math.min(1, dt * 8));
        for (const g of [player, partner]) {
            g.legs[0].r[0] = moving ? Math.sin(time * 10) * .5 : 0;
            g.legs[1].r[0] = -g.legs[0].r[0];
            g.arms[0].r[0] = -g.legs[0].r[0] * .6;
            g.arms[1].r[0] = -g.legs[1].r[0] * .6;
        }
        camera = [player.p[0] + 3.2, 4.4, player.p[2] + 6.6];
        look = [player.p[0] + .3, 1.3, player.p[2] - 3];
        if (Math.hypot(player.p[0], player.p[2] + 9) < 1.3) {
            mode = '';
            $('hud').hidden = true;
            $('pad').hidden = true;
            $('skip').hidden = true;
            $('marker').hidden = true;
            dialog('For my sweetheart', 'Red roses for you', '<p>A little bouquet, because you deserve flowers just because.</p>', [['Go to our café', () => setChapter(4)]]);
        }
    }
    if (mode === 'fireworks') {
        if (Math.floor(time * 1.4) !== Math.floor((time - dt) * 1.4))
            burst(Math.sin(time * 7) * 8, 9 + Math.sin(time * 2) * 3, -13);
        for (const s of sparks) {
            s.age += dt;
            s.v[1] -= dt * 1.1;
            for (let j = 0; j < 3; j++)
                s.o.p[j] += s.v[j] * dt;
            s.o.s = s.o.s.map(() => Math.max(.005, .06 * (1 - s.age / 2)));
            if (s.age > 2)
                s.o.visible = false;
        }
        const dead = new Set(sparks.filter(s => s.age > 2).map(s => s.o));
        world = world.filter(o => !dead.has(o));
        sparks = sparks.filter(s => s.age <= 2);
    }
}
function tick(ms) { const dt = Math.min(.1, (ms - last) / 1000 || 0); last = ms; time += dt; step(dt); render(); requestAnimationFrame(tick); }
const mapping = { ArrowUp: 'up', w: 'up', ArrowDown: 'down', s: 'down', ArrowLeft: 'left', a: 'left', ArrowRight: 'right', d: 'right' };
window.addEventListener('keydown', e => { const k = mapping[e.key] || mapping[e.key.toLowerCase()]; if (k && mode) {
    e.preventDefault();
    keys.add(k);
} });
window.addEventListener('keyup', e => { keys.delete(mapping[e.key] || mapping[e.key.toLowerCase()]); });
window.addEventListener('blur', () => keys.clear());
document.querySelectorAll('[data-key]').forEach(b => { const k = b.dataset.key; b.onpointerdown = e => { e.preventDefault(); b.setPointerCapture(e.pointerId); keys.add(k); }; b.onpointerup = b.onpointercancel = b.onlostpointercapture = () => keys.delete(k); });
$('skip').onclick = () => setChapter(chapter + 1);
$('music').onclick = () => { $('musicBox').hidden = false; if (!$('player').getAttribute('src'))
    $('player').src = 'https://www.youtube.com/embed/A8dH4cKGa6s?autoplay=1&playsinline=1'; };
$('closeMusic').onclick = () => { $('musicBox').hidden = true; };
try {
    init();
    setChapter(0);
    requestAnimationFrame(tick);
}
catch (e) {
    console.error(e);
    $('dialog').innerHTML = '<section class="paper"><h1>Our Paris date</h1><p>This game needs WebGL. Please open it in Chrome or Edge with hardware acceleration enabled.</p></section>';
}
